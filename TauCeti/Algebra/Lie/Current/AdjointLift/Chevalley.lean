/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Adjoint.Exponential
public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Twist
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Adjoint.Perfect
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Semilocal
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.Lie.Current.AdjointLift.Center
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.RingTheory.HahnSeries.TensorProduct

/-!
# Loops of simply connected Chevalley groups fix the centre of the completed enveloping algebra

Let `D` be a Chevalley datum whose weights span the full weight lattice, for instance the simply
connected datum of any Dynkin type (`TauCeti.DynkinType.scChevalleyDatum_weightLattice`). Let `G` be
its group scheme over `ℤ`, `K` a field of characteristic zero, `𝔤` the Lie algebra of `G` over `K`,
and `Φ` any invariant symmetric form on `𝔤`. This file shows that every loop `g ∈ G(K⸨t⸩)` preserves
`Φ` and fixes the centre of the completed enveloping algebra `Û` of the residue central extension
pointwise, at every central value `a`.

The points of the root subgroups act on currents by exponentials of some `ad x`. Since `K⸨t⸩` is a
field and the weights span the full weight lattice, the root subgroups generate `G(K⸨t⸩)`
(`TauCeti.DynkinType.ChevalleyDatum.elementarySubgroup_eq_top_of_weightLattice_eq_top`). The Lie
algebra `𝔤` is perfect
(`TauCeti.DynkinType.ChevalleyDatum.derivedSeries_dual_cotangentSpace_one_eq_top`), so the results
on products of unipotent loops in `TauCeti.Algebra.Lie.Current.AdjointLift.Center` apply to all
loops.

The preservation of invariant forms does not need a field. For every commutative ring `K` and every
commutative `K`-algebra `S` containing `ℚ`, all loops in `G(S⸨t⸩)` preserve the invariant forms on
the Lie algebra over `K` (`TauCeti.DynkinType.ChevalleyDatum.adjointFormStabilizer_eq_top`). If `K`
is a field of characteristic zero and `S` is a finite-dimensional commutative `K`-algebra, they form
a perfect group.

Consequently `G(K⸨t⸩)` preserves every character `χ` of the centre of `Û` and acts coherently on the
discrete `Û`-modules, and on the smooth `U`-modules, with central character `χ`. The equivalence
between the two categories is equivariant. The groups `SLₙ` and `Sp₂ₘ`, with their own coordinate
algebras, are treated in `TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear` and
`TauCeti.Algebra.Lie.Current.AdjointLift.Symplectic`.

## Main definitions

* `TauCeti.CurrentAlgebra.chevalleyLoopEquiv`: the matrices in `G(S⸨t⸩)` as loops preserving `Φ`.
* `TauCeti.CurrentAlgebra.chevalleyLoopDiscreteCentralCharacterMonoidalLeftAction` and
  `TauCeti.CurrentAlgebra.chevalleyLoopSmoothCentralCharacterMonoidalLeftAction`: the coherent
  actions of `G(K⸨t⸩)` on the discrete `Û`-modules and on the smooth `U`-modules with a given
  central character.

## Main results

* `TauCeti.CurrentAlgebra.isPerfect_adjointFormStabilizer_chevalley`: the loops of `G` with
  coefficients in a finite-dimensional commutative algebra over a field of characteristic zero form
  a perfect group.
* `TauCeti.CurrentAlgebra.completedEnvelopingAut_chevalley_apply_eq_self_of_mem_center`: every loop
  of `G` fixes the centre of `Û` pointwise.
* `TauCeti.CurrentAlgebra.comp_centerCongr_completedEnvelopingAut_chevalley_symm`: every loop of `G`
  preserves every character of the centre of `Û`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open CategoryTheory LieAlgebra MonoidalCategory
open TauCeti.DynkinType

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `K`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.CurrentAlgebra

universe u v

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} (hD : D.weightLattice = ⊤)

/-! ### Loops with coefficients in an algebra -/

section Coefficients

variable {K : Type u} [CommRing K] (S : Type*) [CommRing S] [Algebra K S] [Algebra ℚ S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}
  (hΦ : Φ.lieInvariant
    (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra))))

/-- **The matrices in `G(S⸨t⸩)` as loops preserving `Φ`**, for a commutative `K`-algebra `S`
containing `ℚ`. -/
def chevalleyLoopEquiv : D.points S⸨X⸩ ≃* Derivation.adjointFormStabilizer S⸨X⸩ Φ :=
  (D.baseChangePointsMulEquiv K S⸨X⸩).trans <| Subgroup.topEquiv.symm.trans <|
    MulEquiv.subgroupCongr (D.adjointFormStabilizer_eq_top hD hΦ).symm

variable {S}

-- As in `TauCeti.Algebra.AlgebraicGroup.Chevalley.BaseChange`, the simp lemmas are tagged `simp↓`
-- to match before the carrier of `D.coordinateHopfAlgebra` is unfolded in their types.

/-- The loop of a matrix is the corresponding point of the base change of `G` to `K`. -/
@[simp↓]
theorem coe_chevalleyLoopEquiv (g : D.points S⸨X⸩) :
    (chevalleyLoopEquiv hD S hΦ g : WithConv (K ⊗[ℤ] D.coordinateHopfAlgebra →ₐ[K] S⸨X⸩)) =
      D.baseChangePointsMulEquiv K S⸨X⸩ g :=
  (rfl)

/-- The matrix of a loop preserving `Φ` is the matrix of the underlying point. -/
@[simp↓]
theorem chevalleyLoopEquiv_symm_apply (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    (chevalleyLoopEquiv hD S hΦ).symm g = (D.baseChangePointsMulEquiv K S⸨X⸩).symm g :=
  (rfl)

/-- The matrix entries of a loop preserving `Φ` are its values at those of the universal matrix. -/
@[simp↓]
theorem coe_chevalleyLoopEquiv_symm_apply (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    (((chevalleyLoopEquiv hD S hΦ).symm g : D.points S⸨X⸩) :
        Matrix.GeneralLinearGroup (Fin D.dim) S⸨X⸩).val =
      D.coordinateMatrix.map fun h ↦ g.val.ofConv (1 ⊗ₜ h) := by
  rw [chevalleyLoopEquiv_symm_apply, D.coe_baseChangePointsMulEquiv_symm_apply]

/-- **Change of coefficients** along a map `φ : S → T` of commutative `K`-algebras containing
`ℚ` is the coefficientwise map on matrices. -/
theorem adjointFormStabilizerMap_chevalleyLoopEquiv {T : Type*} [CommRing T] [Algebra K T]
    [Algebra ℚ T] (φ : S →ₐ[K] T) (g : D.points S⸨X⸩) :
    Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) (chevalleyLoopEquiv hD S hΦ g) =
      chevalleyLoopEquiv hD T hΦ ((D.pointsPresentation _).map (D.pointsPresentation _)
        (HahnSeries.mapAlgHom φ : S⸨X⸩ →ₐ[K] T⸨X⸩) g) := by
  apply Subtype.ext
  rw [Derivation.coe_adjointFormStabilizerMap, coe_chevalleyLoopEquiv, coe_chevalleyLoopEquiv,
    D.mapValue_baseChangePointsMulEquiv]

end Coefficients

variable {K : Type u} [Field K] [CharZero K]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}

include hD in
/-- **The group of loops of `G` is perfect**, for loops with coefficients in a finite-dimensional
commutative algebra `S` over a field `K` of characteristic zero. -/
theorem isPerfect_adjointFormStabilizer_chevalley (S : Type*) [CommRing S] [Algebra K S]
    [Module.Finite K S] (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))) :
    Group.IsPerfect (Derivation.adjointFormStabilizer S⸨X⸩ Φ) := by
  let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
  have := HahnSeries.isArtinianRing_of_finite ℤ S K
  have hu {k : K} (hk : k ≠ 0) : IsUnit (algebraMap K S⸨X⸩ k) := hk.isUnit.map _
  -- The unit `2` of `S⸨t⸩` has `2 ^ 2 - 1 = 3`.
  have := D.isPerfect_points_of_finite_maximalSpectrum S⸨X⸩ hD (s := (hu two_ne_zero).unit)
    (by rw [IsUnit.unit_spec, ← map_pow, ← map_one (algebraMap K S⸨X⸩), ← map_sub]
        exact hu (by norm_num))
  exact .ofSurjective (f := (chevalleyLoopEquiv hD S hΦ).toMonoidHom)
    (chevalleyLoopEquiv hD S hΦ).surjective

/-! ### Loops over a field fix the centre -/

include hD in
/-- **Every loop of `G` fixes the centre of the completed enveloping algebra pointwise**, for
every invariant symmetric form `Φ` and every central value `a`. -/
theorem completedEnvelopingAut_chevalley_apply_eq_self_of_mem_center
    (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra))))
    (hΦs : Φ.IsSymm) (a : K)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    (loopMaurerCartanAction K _ Φ).completedEnvelopingAut hΦ hΦs a g z = z := by
  let _ : Module ℚ (currentAlgebra K (Module.Dual K
      (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))) :=
    Module.compHom _ (algebraMap ℚ K)
  refine completedEnvelopingAut_apply_eq_self_of_mem_adjointExpSubgroup hΦ hΦs a
    (D.derivedSeries_dual_cotangentSpace_one_eq_top K) ?_ hz
  rw [D.adjointExpSubgroup_eq_top (D.elementarySubgroup_eq_top_of_weightLattice_eq_top _ hD)]
  exact Subgroup.mem_top _

/-! ### The action on modules with a fixed central character -/

variable {hΦ : Φ.lieInvariant
    (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}
  {hΦs : Φ.IsSymm} {a : K} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K)

include hD in
/-- Every loop of `G` preserves every character of the centre of the completed enveloping
algebra. -/
theorem comp_centerCongr_completedEnvelopingAut_chevalley_symm
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    χ.comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq
    (fun z ↦ completedEnvelopingAut_chevalley_apply_eq_self_of_mem_center hD hΦ hΦs a g z.property)
    χ

/-- **The loop group action on discrete modules with a fixed central character.** The group
`G(K⸨t⸩)` acts coherently on the discrete modules over the completed enveloping algebra on which
the centre acts through `χ`, by twisting. -/
abbrev chevalleyLoopDiscreteCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (D.points K⸨X⸩))
      (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (loopMaurerCartanAction K _ Φ).discreteCentralCharacterMonoidalLeftAction χ
    (chevalleyLoopEquiv hD K hΦ).toMonoidHom
    (fun _ ↦ comp_centerCongr_completedEnvelopingAut_chevalley_symm hD χ _)

/-- **The loop group action on smooth modules with a fixed central character.** The group
`G(K⸨t⸩)` acts coherently on the smooth modules over `U(ĝ) / (ι K - a)` on which the centre of
the completed enveloping algebra acts through `χ`, by twisting. -/
abbrev chevalleyLoopSmoothCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (D.points K⸨X⸩))
      (smoothCentralCharacterModules.{v} χ).FullSubcategory :=
  (loopMaurerCartanAction K _ Φ).smoothCentralCharacterMonoidalLeftAction χ
    (chevalleyLoopEquiv hD K hΦ).toMonoidHom
    (fun _ ↦ comp_centerCongr_completedEnvelopingAut_chevalley_symm hD χ _)

/-- Extension to the completion, from smooth to discrete modules with central character `χ`, is
equivariant for the actions of `G(K⸨t⸩)`. -/
abbrev leftLinearChevalleyLoopSmoothCentralCharacterModulesEquivalenceFunctor :
    letI := chevalleyLoopSmoothCentralCharacterMonoidalLeftAction.{u, v} hD χ
    letI := chevalleyLoopDiscreteCentralCharacterMonoidalLeftAction.{u, v} hD χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).functor.LeftLinear
      (Discrete (D.points K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceFunctor χ _ _
    ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut_comp_toCompletedEnveloping
      (chevalleyLoopEquiv hD K hΦ).toMonoidHom) _ _

/-- Restriction to the enveloping algebra, from discrete to smooth modules with central character
`χ`, is equivariant for the actions of `G(K⸨t⸩)`. -/
abbrev leftLinearChevalleyLoopSmoothCentralCharacterModulesEquivalenceInverse :
    letI := chevalleyLoopSmoothCentralCharacterMonoidalLeftAction.{u, v} hD χ
    letI := chevalleyLoopDiscreteCentralCharacterMonoidalLeftAction.{u, v} hD χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).inverse.LeftLinear
      (Discrete (D.points K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceInverse χ _ _
    ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut_comp_toCompletedEnveloping
      (chevalleyLoopEquiv hD K hΦ).toMonoidHom) _ _

end TauCeti.CurrentAlgebra
