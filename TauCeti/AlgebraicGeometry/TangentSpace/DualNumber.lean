/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
public import TauCeti.AlgebraicGeometry.TangentSpace.Map
public import TauCeti.RingTheory.LocalRing.DualNumber
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# The tangent vector of a point with values in the dual numbers

Let `X` be a scheme over a field `k`, and `y : Spec k[ε] ⟶ X` a morphism over `Spec k` taking the
closed point to `x`. Pulling germs back along `y` gives a homomorphism `𝒪_{X,x} → k[ε]` of
`k`-algebras, whose `ε`-part is a functional on `𝔪_x ⧸ 𝔪_x ^ 2`: the tangent vector of `y`. On the
class of the germ of a regular function `s` vanishing at `x` it is the `ε`-part of the value of `s`
at `y`.

The tangent space is taken in the form `Module.Dual k (ZariskiCotangentSpace X x)` of
`AlgebraicGeometry.Scheme.Hom.tangentMap`; at a point with residue field `k`, such as `x`, it is the
Zariski tangent space, by `TauCeti.AlgebraicGeometry.zariskiTangentSpaceEquivDual`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.dualNumberTangentVector`: the tangent vector of `y`.
* `AlgebraicGeometry.Scheme.Hom.dualNumberTangentVector_toCotangent_germ`: its values on classes of
  regular functions.
* `AlgebraicGeometry.Scheme.Hom.tangentMap_dualNumberTangentVector`: the tangent map of `g` takes
  the tangent vector of `y` to that of `y ≫ g`.
* `AlgebraicGeometry.Scheme.Hom.dualNumberTangentVector_eq_zero_iff`: the tangent vector of `y`
  vanishes exactly when the values at `y` of all regular functions near `x` lie in `k`.
* `AlgebraicGeometry.Scheme.Hom.ext_of_dualNumberTangentVector_eq`: `y` is determined by `x` and its
  tangent vector.
* `AlgebraicGeometry.Scheme.Hom.exists_dualNumberTangentVector_eq`: at a point with residue field
  `k`, every tangent vector is that of a `k[ε]`-point.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TauCeti.AlgebraicGeometry

open scoped DualNumber

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]

/-- The pull-back of germs along a morphism `y : Spec k[ε] ⟶ X` over `Spec k` taking the closed
point to `x`, as a homomorphism `𝒪_{X,x} → k[ε]` of `k`-algebras. -/
private def dualNumberStalkAlgHom (y : Spec (.of k[ε]) ⟶ X) [y.IsOver (Spec (.of k))] {x : X}
    (h : y (specClosedPoint (.of k[ε])) = x) : X.presheaf.stalk x →ₐ[k] k[ε] :=
  (StructureSheaf.closedPointStalkAlgEquiv k (.of k[ε])).toAlgHom.comp (y.stalkAlgHom k h)

private theorem dualNumberStalkAlgHom_germ (y : Spec (.of k[ε]) ⟶ X) [y.IsOver (Spec (.of k))]
    {x : X} (h : y (specClosedPoint (.of k[ε])) = x) {U : X.Opens} (hx : x ∈ U) (s : Γ(X, U)) :
    y.dualNumberStalkAlgHom h (X.presheaf.germ U x hx s) = y.sectionValue s := by
  subst h
  rw [dualNumberStalkAlgHom, AlgHom.comp_apply, stalkAlgHom_rfl_apply, AlgEquiv.coe_toAlgHom,
    StructureSheaf.closedPointStalkAlgEquiv_stalkMap, sectionValue_of_apply_closedPoint_mem _ hx,
    CommRingCat.comp_apply]

/-- **The tangent vector at `x` of a point `y : Spec k[ε] ⟶ X`** over `Spec k` taking the closed
point to `x`: the `ε`-part of the pull-back of germs, as a functional on `𝔪_x ⧸ 𝔪_x ^ 2`. -/
def dualNumberTangentVector (y : Spec (.of k[ε]) ⟶ X) [y.IsOver (Spec (.of k))] {x : X}
    (h : y (specClosedPoint (.of k[ε])) = x) : Module.Dual k (ZariskiCotangentSpace X x) :=
  (y.dualNumberStalkAlgHom h).dualNumberDerivative

/-- **The tangent vector of `y` on a regular function.** If `s` is regular on a neighbourhood of `x`
and vanishes at `x`, the tangent vector of `y` takes the class of the germ of `s` to the `ε`-part
of the value of `s` at `y`. -/
@[simp]
theorem dualNumberTangentVector_toCotangent_germ (y : Spec (.of k[ε]) ⟶ X)
    [y.IsOver (Spec (.of k))] {x : X} (h : y (specClosedPoint (.of k[ε])) = x) {U : X.Opens}
    (hx : x ∈ U) (s : Γ(X, U)) (hs : X.presheaf.germ U x hx s ∈ maximalIdeal _) :
    y.dualNumberTangentVector h (Ideal.toCotangent _ ⟨X.presheaf.germ U x hx s, hs⟩) =
      (y.sectionValue s).snd := by
  rw [dualNumberTangentVector, AlgHom.dualNumberDerivative_toCotangent,
    dualNumberStalkAlgHom_germ]

/-- The tangent vector of `y` vanishes exactly when the values at `y` of the regular functions near
`x` have `ε`-part zero. -/
theorem dualNumberTangentVector_eq_zero_iff (y : Spec (.of k[ε]) ⟶ X)
    [y.IsOver (Spec (.of k))] {x : X} (h : y (specClosedPoint (.of k[ε])) = x) :
    y.dualNumberTangentVector h = 0 ↔
      ∀ U : X.Opens, x ∈ U → ∀ s : Γ(X, U), (y.sectionValue s).snd = 0 := by
  rw [dualNumberTangentVector, AlgHom.dualNumberDerivative_eq_zero_iff]
  refine ⟨fun H U hx s ↦ ?_, fun H a ↦ ?_⟩
  · rw [← y.dualNumberStalkAlgHom_germ h hx s, H]
  · obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [dualNumberStalkAlgHom_germ, H U hx s]

/-- **A `k[ε]`-point is determined by its tangent vector**: two morphisms `Spec k[ε] ⟶ X` over
`Spec k` that take the closed point to `x` and have the same tangent vector at `x` are equal. -/
theorem ext_of_dualNumberTangentVector_eq {y y' : Spec (.of k[ε]) ⟶ X} [y.IsOver (Spec (.of k))]
    [y'.IsOver (Spec (.of k))] {x : X} (h : y (specClosedPoint (.of k[ε])) = x)
    (h' : y' (specClosedPoint (.of k[ε])) = x)
    (H : y.dualNumberTangentVector h = y'.dualNumberTangentVector h') : y = y' := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  refine ext_of_sectionValue_eq hU
    (Scheme.preimage_eq_top_of_closedPoint_mem _ (h'.symm ▸ hx)) fun s ↦ ?_
  rw [← y.dualNumberStalkAlgHom_germ h hx s, ← y'.dualNumberStalkAlgHom_germ h' hx s,
    AlgHom.dualNumberDerivative_injective H]

/-- **Every tangent vector comes from a `k[ε]`-point**: at a point `x` with residue field `k`, every
functional on `𝔪_x ⧸ 𝔪_x ^ 2` is the tangent vector of a morphism `Spec k[ε] ⟶ X` over `Spec k`
taking the closed point to `x`, which is unique by `ext_of_dualNumberTangentVector_eq`. -/
theorem exists_dualNumberTangentVector_eq {x : X}
    (hx : Function.Surjective (algebraMap k (X.residueField x)))
    (v : Module.Dual k (ZariskiCotangentSpace X x)) :
    ∃ (y : Spec (.of k[ε]) ⟶ X) (_ : y.IsOver (Spec (.of k)))
      (h : y (specClosedPoint (.of k[ε])) = x), y.dualNumberTangentVector h = v := by
  obtain ⟨φ, rfl⟩ := AlgHom.exists_dualNumberDerivative_eq
    ((X.algebraMap_residueField_surjective_iff k x).mp hx) v
  obtain ⟨y, hy, h, rfl⟩ := Scheme.exists_stalkAlgHom_eq φ
  exact ⟨y, hy, h, by rw [dualNumberTangentVector, dualNumberStalkAlgHom]⟩

/-- **The tangent map on tangent vectors of `k[ε]`-points**: the tangent map of `g : X ⟶ Y` takes
the tangent vector of `y` to the tangent vector of `y ≫ g`. -/
theorem tangentMap_dualNumberTangentVector (y : Spec (.of k[ε]) ⟶ X) [y.IsOver (Spec (.of k))]
    (g : X ⟶ Y) [g.IsOver (Spec (.of k))] {x : X} {z : Y}
    (h : y (specClosedPoint (.of k[ε])) = x) (hg : g x = z)
    (h' : (y ≫ g) (specClosedPoint (.of k[ε])) = z) :
    g.tangentMap k hg (y.dualNumberTangentVector h) = (y ≫ g).dualNumberTangentVector h' := by
  rw [dualNumberTangentVector, dualNumberTangentVector, dualNumberStalkAlgHom,
    dualNumberStalkAlgHom, stalkAlgHom_comp k y g h hg h', ← AlgHom.comp_assoc,
    AlgHom.dualNumberDerivative_comp (ψ := g.stalkAlgHom k hg), tangentMap_eq_dualMap]

end AlgebraicGeometry.Scheme.Hom
