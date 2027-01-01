/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Polystable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.ClosedOrbit
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.Polystable
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.CartanDecomposition
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.GL2.Subgroups
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimplification

/-!
# Semisimple crossed cocycles with values in `GL_n`

Let `Γ` act trivially on `GL_n` over a field `k`. A crossed cocycle of `Γ` with values in `GL_n(k)`
is then a homomorphism `r : Γ → GL_n(k)`, that is, a representation of `Γ` on `k ^ n`. This file
proves that the crossed cocycle is semisimple exactly when the representation is semisimple. For
example, a nontrivial homomorphism from `Γ` to the upper unitriangular subgroup of `GL_2(k)` is not
semisimple. This example works over every commutative ring `k`.

If a finitely generated group acts on `GL_n` through a finite group, in any way, then the semisimple
crossed cocycles over an algebraically closed field have closed gauge orbits.

For a group `Γ` that does not have to be finitely generated, a polystable homomorphism
`r : Γ → GL_n(k)` over an algebraically closed field is semisimple, because its semisimple limit
along a cocharacter is conjugate to it.

## Main results

* `TauCeti.CrossedCocycle.isSemisimple_iff_isSemisimpleRepresentation_ofGL`: the comparison.
* `TauCeti.CrossedCocycle.not_isSemisimple_of_upperRightHom`: the unipotent example.
* `TauCeti.CrossedCocycle.IsSemisimple.hasClosedGaugeOrbit_generalLinear`: semisimple crossed
  cocycles with values in `GL_n` have closed gauge orbits.
* `TauCeti.crossedCocycleFunctor.IsPolystable.isSemisimpleRepresentation_ofGL`: polystable
  homomorphisms to `GL_n(k)` are semisimple.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.2.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat TauCeti.GeneralLinear TauCeti.GeneralLinear.Dynamic
open TauCeti.crossedCocycleFunctor

namespace TauCeti.CrossedCocycle

universe u

variable {k : Type u} {Q : Type u} [Finite Q] [Group Q]
variable {Γ : Type*} [Group Γ] {η : Γ →* Q}

/-- **Semisimple representations.** Let `Γ` act trivially on `GL_n`. The crossed cocycle given by a
homomorphism `r : Γ → GL_n(k)` is semisimple exactly when the representation of `Γ` on `k ^ n` is
semisimple. -/
theorem isSemisimple_iff_isSemisimpleRepresentation_ofGL [Field k] {n : ℕ}
    {ρ : Q →* Aut (coordinateHopfAlgebra k n)} (hρ : ρ.comp η = 1)
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} {r : Γ →* Matrix.GeneralLinearGroup (Fin n) k}
    (hr : ∀ γ, c γ = (pointsMulEquiv n).symm (r γ)) :
    c.IsSemisimple ↔ (Representation.ofGL r).IsSemisimpleRepresentation := by
  rw [isSemisimple_iff_isGCompletelyReducible_range hρ
    (φ := (pointsMulEquiv n).symm.toMonoidHom.comp r) hr,
    MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi,
    Subgroup.isGCompletelyReducible_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Let `Γ` act trivially on `GL_2` over a commutative ring. A homomorphism
`γ ↦ !![1, a γ; 0, 1]` that is not trivial is not semisimple. -/
theorem not_isSemisimple_of_upperRightHom [CommRing k]
    {ρ : Q →* Aut (coordinateHopfAlgebra k 2)} (hρ : ρ.comp η = 1)
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} {a : Γ → k}
    (hc : ∀ γ, c γ = (pointsMulEquiv 2).symm (Matrix.GeneralLinearGroup.upperRightHom (a γ)))
    {γ : Γ} (hγ : a γ ≠ 0) : ¬ c.IsSemisimple := by
  intro h
  have hρ' (δ : Γ) : ρ (η δ) = 1 := DFunLike.congr_fun hρ δ
  obtain ⟨u, -, hu⟩ := h.exists_smul_eq_one (l := GL2.dynamicCocharacter)
    (fun δ ↦ by ext; simp [hρ']) fun δ ↦
      (mem_dynamicUnipotent_iff _).mpr ⟨a δ, by rw [hc, MulEquiv.apply_symm_apply]⟩
  have hact : pointsAction ρ k (η γ) u = u := by
    ext
    simp [hρ']
  have h1 : c γ = 1 := by simpa [hact] using DFunLike.congr_fun hu γ
  rw [hc, map_eq_one_iff _ (MulEquiv.injective _)] at h1
  exact hγ (Matrix.GeneralLinearGroup.injective_upperRightHom
    (h1.trans (AddChar.map_zero_eq_one _).symm))

/-- The functor of points of the affine group `Spec K`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " K "]" => HopfAlgebra.pointsFunctor (R := k) (H := K)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

/-- **Semisimple crossed cocycles with values in `GLₙ` have closed gauge orbits.** Here `k` is an
algebraically closed field, and `Γ` is a finitely generated group that acts on `GLₙ` through a
finite group, by any automorphisms of the algebraic group. -/
theorem IsSemisimple.hasClosedGaugeOrbit_generalLinear [Field k] [IsAlgClosed k] [Group.FG Γ]
    {n : ℕ} {ρ : Q →* Aut (coordinateHopfAlgebra k n)}
    {c : CrossedCocycle ((pointsAction ρ k).comp η)} (hc : c.IsSemisimple) :
    HasClosedGaugeOrbit 𝐏[k, coordinateHopfAlgebra k n]
      (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _) (θ := η) c :=
  hc.hasClosedGaugeOrbit (hasCartanDecomposition_diagonalTorusCoordinateMap k n)

/-- **Polystable homomorphisms to `GL_n` are semisimple.** Let `k` be an algebraically closed field,
and let a monoid `M` act on `GL_n` such that the group `Γ` acts trivially through `q`. If the
crossed cocycle given by a homomorphism `r : Γ →* GL_n(k)` is polystable, then the representation of
`Γ` on `k ^ n` is semisimple, since `r` is conjugate to its semisimple limit along a cocharacter. -/
theorem _root_.TauCeti.crossedCocycleFunctor.IsPolystable.isSemisimpleRepresentation_ofGL [Field k]
    [IsAlgClosed k] {M : Type*} [Monoid M] {q : Γ →* M} {n : ℕ}
    {φ : ∀ R, M →* MulAut (𝐏[k, coordinateHopfAlgebra k n].obj R)}
    {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (a : M)
      (x : 𝐏[k, coordinateHopfAlgebra k n].obj R),
      𝐏[k, coordinateHopfAlgebra k n].map f (φ R a x) =
        φ T a (𝐏[k, coordinateHopfAlgebra k n].map f x)}
    {c : CrossedCocycle ((φ (.of k k)).comp q)} (hc : IsPolystable φ hφ c)
    (h : ∀ R, (φ R).comp q = 1) {r : Γ →* Matrix.GeneralLinearGroup (Fin n) k}
    (hr : ∀ γ, c γ = (pointsMulEquiv n).symm (r γ)) :
    (Representation.ofGL r).IsSemisimpleRepresentation := by
  obtain ⟨l, hl, s, hs, hss⟩ := r.exists_isSemisimpleRepresentation_limit
  -- The crossed cocycle of a homomorphism, for the action on points of the trivial action of `Γ`.
  let d (t : Γ →* Matrix.GeneralLinearGroup (Fin n) k) : CrossedCocycle
      ((pointsAction (1 : Γ →* Aut (coordinateHopfAlgebra k n)) k).comp (.id Γ)) :=
    .ofMonoidHom ((pointsMulEquiv n).symm.toMonoidHom.comp t) fun _ _ ↦ by
      rw [pointsAction_one, MonoidHom.comp_apply, _root_.one_apply, MulAut.one_apply]
  have hd (t : Γ →* Matrix.GeneralLinearGroup (Fin n) k) (γ : Γ) :
      d t γ = (pointsMulEquiv n).symm (t γ) := CrossedCocycle.ofMonoidHom_apply _ _ _
  have hlim : IsCocharacterLimit l (d r) (d s) :=
    (isCocharacterLimit_iff_of_comp_eq fun γ ↦ by ext; simp).2 fun γ ↦ by
      simpa only [hd] using ⟨hl γ, hs γ⟩
  obtain ⟨g, hg⟩ := hlim.exists_smul_eq_of_isPolystable <|
    (isPolystable_congr (fun R ↦ (h R).trans ((MonoidHom.comp_id _).trans
      (pointsAction_one (H := coordinateHopfAlgebra k n) R)).symm)
      fun γ ↦ (hr γ).trans (hd r γ).symm).1 hc
  have hconj (γ : Γ) : pointsMulEquiv n g * r γ = s γ * pointsMulEquiv n g := by
    have h := DFunLike.congr_fun hg γ
    rw [CrossedCocycle.smul_apply, hd, hd, MonoidHom.comp_apply, pointsAction_one,
      _root_.one_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h
    simpa using congrArg (pointsMulEquiv n) h
  exact (Matrix.GeneralLinearGroup.ofGLIntertwiner _ hconj).isSemisimpleRepresentation_iff.2 hss

end TauCeti.CrossedCocycle
