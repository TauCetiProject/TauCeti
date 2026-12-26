/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The rank of the differentials of a smooth morphism

For a smooth morphism of schemes `f : X ⟶ S`, the sheaf of relative differentials `Ω_{X/S}` is
finite locally free ([Stacks, Tag 02G1]), and so are its exterior powers `Ωᵖ_{X/S}`. If `f` is
smooth of relative dimension `n`, then `Ω_{X/S}` has rank `n` and `Ωᵖ_{X/S}` has rank `n.choose p`
at every point. So `Ωᵖ_{X/S}` vanishes for `p > n`, in particular for `f` étale and `p > 0`.

The base `S` is any scheme. For schemes over `Spec R`, see
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The sheaf of relative differentials of a smooth morphism, as a finite locally free sheaf. -/
noncomputable def finiteLocallyFreeDifferentials [Smooth f] : FiniteLocallyFreeSheaf X :=
  ⟨f.relativeDifferentials, f.isFiniteLocallyFree_relativeDifferentials⟩

/-- The underlying sheaf of `f.finiteLocallyFreeDifferentials` is `Ω_{X/S}`. -/
@[simp]
lemma finiteLocallyFreeDifferentials_obj [Smooth f] :
    f.finiteLocallyFreeDifferentials.obj = f.relativeDifferentials :=
  (rfl)

/-- The differentials of a morphism smooth of relative dimension `n` have rank `n` at every
point. -/
theorem rank_finiteLocallyFreeDifferentials_apply (n : ℕ) [SmoothOfRelativeDimension n f] (x : X) :
    haveI := SmoothOfRelativeDimension.smooth n f
    f.finiteLocallyFreeDifferentials.rank x = n := by
  have := SmoothOfRelativeDimension.smooth n f
  obtain ⟨U, hU, V, hV, hxV, e, h⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, U) Γ(X, V) := h
  have : Algebra.IsStandardSmooth Γ(S, U) Γ(X, V) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let b := Module.Free.chooseBasis Γ(X, V) Ω[Γ(X, V)⁄Γ(S, U)]
  have hcard : Cardinal.mk (Module.Free.ChooseBasisIndex Γ(X, V) Ω[Γ(X, V)⁄Γ(S, U)]) = n :=
    b.mk_eq_rank''.trans (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)
  have : Finite (Module.Free.ChooseBasisIndex Γ(X, V) Ω[Γ(X, V)⁄Γ(S, U)]) :=
    Cardinal.mk_lt_aleph0_iff.1 (hcard ▸ Cardinal.natCast_lt_aleph0)
  -- `x` is the image of a point of the canonical chart `Spec Γ(X, V) ⟶ X`, and the pullback of
  -- `Ω_{X/S}` along the chart is the free sheaf on `b`.
  obtain ⟨y, rfl⟩ : x ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_eq_of_iso
      (F := FiniteLocallyFreeSheaf.free _ _)
      (eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
          (congrArg _ f.finiteLocallyFreeDifferentials_obj)) ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app
          f.relativeDifferentials).symm ≪≫
        f.relativeDifferentialsRestrictFromSpecIso hU hV e ≪≫
        (tilde.functor _).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp _ ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj _ _).symm),
    FiniteLocallyFreeSheaf.rank_free_apply, Nat.card, hcard, Cardinal.toNat_natCast]

/-- For `f` smooth of relative dimension `n`, the sheaf `Ωᵖ_{X/S}` of relative `p`-forms has rank
`n.choose p` at every point. -/
theorem rank_exteriorPower_finiteLocallyFreeDifferentials_apply (n p : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    haveI := SmoothOfRelativeDimension.smooth n f
    ((FiniteLocallyFreeSheaf.exteriorPower X p).obj f.finiteLocallyFreeDifferentials).rank x =
      n.choose p := by
  have := SmoothOfRelativeDimension.smooth n f
  rw [FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
    f.rank_finiteLocallyFreeDifferentials_apply n]

/-- For `f` smooth of relative dimension `n`, there are no nonzero relative `p`-forms for
`p > n`. -/
theorem isZero_exteriorPower_relativeDifferentials {n p : ℕ} [SmoothOfRelativeDimension n f]
    (hp : n < p) :
    IsZero ((SheafOfModules.exteriorPower X.sheaf p).obj f.relativeDifferentials) := by
  have := SmoothOfRelativeDimension.smooth n f
  rw [← f.finiteLocallyFreeDifferentials_obj, ← FiniteLocallyFreeSheaf.exteriorPower_obj_obj]
  exact (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).2 fun x ↦ by
    rw [f.rank_exteriorPower_finiteLocallyFreeDifferentials_apply n, Nat.choose_eq_zero_of_lt hp]

end AlgebraicGeometry.Scheme.Hom
