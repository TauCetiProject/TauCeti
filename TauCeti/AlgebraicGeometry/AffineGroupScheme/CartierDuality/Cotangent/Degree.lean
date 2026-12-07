/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Degree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Equiv
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Torsion
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.FinitePresentation

/-!
# Fargues's degree of a finite locally free group scheme

Let `v` be an additive valuation on a commutative ring `R`, for instance the valuation of the ring
of integers `O_K` of a henselian rank-one valued field, normalised by `v(p) = 1`. Fargues defines
the *degree* of a finite locally free commutative group scheme `G` over `Spec R` as the degree of
its module of invariant differentials `ω_G`, that is, the valuation of the zeroth Fitting ideal
`Fitt₀ ω_G`. Here `ω_G` is the conormal module `cotangentSpaceFunctor`, the augmentation ideal of
the coordinate Hopf algebra modulo its square.

The degree is the invariant in which the Harder–Narasimhan filtration of a finite flat group
scheme and the bounds on canonical subgroups are phrased. It is not a length: over `O_C` a group
with `ω_G ≅ O_C ⧸ p^{1/2}` has degree `1/2`, although `ω_G` has no finite composition series.

## Main definitions

* `FiniteLocallyFreeCommAffineGroupSchemeCat.degree v G`: Fargues's degree `v(Fitt₀ ω_G)`.

## Main results

* `degree_eq_sum_of_linearEquiv`: if `ω_G ≅ ∏ i, R ⧸ (x i)` then `deg G = ∑ i, v (x i)`.
* `degree_eq_zero_iff`: over a Bézout ring, for `v` vanishing only at units, `deg G = 0` exactly
  when `ω_G = 0`.
* `degree_eq_zero_of_formallyUnramified`: étale groups have degree zero.
* `isTorsion_cotangentSpaceFunctor_obj`: over a local ring, the order of `G`, the rank of its
  coordinate algebra, kills `ω_G`; so `ω_G` is torsion when the order is a non-zero-divisor.
* `degree_ne_top`: over a valuation ring, the degree of a group whose order is nonzero in `R` is
  finite; in particular this holds in characteristic zero (`degree_ne_top_of_charZero`).
* `degree_baseChange`: the degree is invariant under an extension of valued rings.
* `degree_eq_of_adjoinRootEquiv`, `degree_eq_sum_roots`: for `G = Spec R[T]/(f)` with unit
  section `T = t₀`, `deg G = v(f′(t₀))`, the sum of the valuations of `t₀ - y` over the other roots.
* `ConstantGroup.degree_finiteLocallyFreeGroupScheme`: a finite constant group has degree zero.
* `DiagonalizableGroup.degree_finiteLocallyFreeGroupScheme_zmod`: `deg μₙ = v(n)`, so
  `deg μ_{pᵏ} = k` when `v(p) = 1`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §2, Définition 3, and §3, Définition 4.
-/

public section

open CategoryTheory Opposite

open scoped Polynomial

open scoped TensorProduct

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation R Γ)

/-- **Fargues's degree** of a finite locally free commutative affine group scheme `G` over
`Spec R`: the degree `v(Fitt₀ ω_G)` (`AddValuation.fittingDegree`) of its conormal module
`ω_G`, the cotangent space at the identity. -/
noncomputable def degree (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) : Γ :=
  v.fittingDegree ((cotangentSpaceFunctor R).obj (op G))

/-- Isomorphic finite locally free bicommutative Hopf algebras have cotangent spaces of the same
degree. -/
private theorem fittingDegree_cotangentSpace_congr
    {A B : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (e : A ≅ B) :
    v.fittingDegree (Bialgebra.CotangentSpace R A) =
      v.fittingDegree (Bialgebra.CotangentSpace R B) :=
  v.fittingDegree_congr (Bialgebra.cotangentSpaceEquiv (A := A) (A' := B)
    (CommHopfAlgCat.ofIso ((forget₂ _ (CommHopfAlgCat R)).mapIso e)))

/-- The degree of `G` is the degree of the cotangent space of its coordinate Hopf algebra. -/
theorem degree_eq_fittingDegree_cotangentSpace
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    degree v G = v.fittingDegree (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R G)) :=
  (rfl)

/-- Isomorphic group schemes have the same degree. -/
theorem degree_congr {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
    (e : G ≅ H) : degree v G = degree v H :=
  (v.fittingDegree_congr ((cotangentSpaceFunctor R).mapIso e.op).toLinearEquiv).symm

/-- The degree of the Hopf spectrum of a finite locally free bicommutative Hopf algebra `A` is the
degree of the cotangent space of `A`. -/
theorem degree_functor_obj (A : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    degree v
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor.obj (op A)) =
      v.fittingDegree (Bialgebra.CotangentSpace R A) := by
  -- The coordinate Hopf algebra of the spectrum of `A` is `A`, up to the unit isomorphism.
  rw [degree_eq_fittingDegree_cotangentSpace]
  exact (fittingDegree_cotangentSpace_congr v
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.unitIso.app A)).symm

/-- If `Fitt₀ ω_G` is generated by `x`, the degree of `G` is `v x`, for `v` nonnegative on `R`. -/
theorem degree_eq_of_fittingIdeal_eq_span (hv : ∀ x, 0 ≤ v x)
    {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {x : R}
    (h : fittingIdeal R ((cotangentSpaceFunctor R).obj (op G)) 0 = Ideal.span {x}) :
    degree v G = v x :=
  v.fittingDegree_eq_of_fittingIdeal_eq_span hv h

/-- If `ω_G ≅ ∏ i, R ⧸ (x i)`, the degree of `G` is `∑ i, v (x i)`, for `v` nonnegative on `R`. -/
theorem degree_eq_sum_of_linearEquiv (hv : ∀ x, 0 ≤ v x)
    {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} {ι : Type*} [Fintype ι]
    {x : ι → R}
    (e : (cotangentSpaceFunctor R).obj (op G) ≃ₗ[R] ((i : ι) → R ⧸ Ideal.span {x i})) :
    degree v G = ∑ i, v (x i) :=
  (v.fittingDegree_congr e).trans (v.fittingDegree_pi_quotient_span_singleton hv x)

/-- A group scheme whose coordinate Hopf algebra is formally unramified, such as an étale group,
has degree zero. -/
theorem degree_eq_zero_of_formallyUnramified (hv : ∀ x, 0 ≤ v x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    [Algebra.FormallyUnramified R (coordinateHopfAlgebra R G)] : degree v G = 0 := by
  rw [degree_eq_fittingDegree_cotangentSpace]
  exact v.fittingDegree_eq_zero_of_subsingleton hv

section IsBezout

variable [IsBezout R]

/-- Over a Bézout ring, such as a valuation ring, for `v` nonnegative and vanishing only at units,
a group scheme has degree zero exactly when its conormal module vanishes. -/
theorem degree_eq_zero_iff (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    degree v G = 0 ↔ Subsingleton ((cotangentSpaceFunctor R).obj (op G)) :=
  v.fittingDegree_eq_zero_iff hv hunit

/-- **The degree is invariant under extension of valued rings.** For an `R`-algebra `S` with an
additive valuation `w` nonnegative on `S` and extending `v`, the base change of `G` to `Spec S`
has the same degree as `G`. -/
theorem degree_baseChange (S : Type u) [CommRing S] [Algebra R S] (w : AddValuation S Γ)
    (hw : ∀ x, 0 ≤ w x) (hvw : ∀ a, w (algebraMap R S a) = v a)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    degree w ((baseChangeFunctor R S).obj G) = degree v G := by
  let A := coordinateHopfAlgebra R G
  have : Module.FinitePresentation R (Bialgebra.CotangentSpace R A) :=
    inferInstanceAs (Module.FinitePresentation R ((cotangentSpaceFunctor R).obj (op G)))
  -- `baseChange` is reducible, so its finiteness instance has to be supplied by name.
  have : Module.Finite S (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S A) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.finite _
  rw [degree_eq_fittingDegree_cotangentSpace, degree_eq_fittingDegree_cotangentSpace,
    fittingDegree_cotangentSpace_congr w (coordinateHopfAlgebraBaseChangeIso S G),
    ← v.fittingDegree_baseChange w hw hvw]
  exact w.fittingDegree_congr (Bialgebra.cotangentSpaceBaseChangeEquiv R S A).symm

end IsBezout

section ValuationRing

/-- Over a local ring, the conormal module of a group scheme whose order is a non-zero-divisor
of `R` is torsion: the order kills it. -/
theorem isTorsion_cotangentSpaceFunctor_obj [IsLocalRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (hG : (Module.finrank R (coordinateHopfAlgebra R G) : R) ∈ nonZeroDivisors R) :
    Module.IsTorsion R ((cotangentSpaceFunctor R).obj (op G)) := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  intro x
  exact ⟨⟨_, hG⟩, Bialgebra.finrank_smul_cotangentSpace_eq_zero (A := coordinateHopfAlgebra R G) x⟩

variable [IsDomain R] [ValuationRing R]

/-- Over a valuation ring, for `v` infinite only at zero, a group scheme whose order is nonzero
in `R` has finite degree. -/
theorem degree_ne_top (hsupp : ∀ x, v x = ⊤ → x = 0)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (hG : (Module.finrank R (coordinateHopfAlgebra R G) : R) ≠ 0) : degree v G ≠ ⊤ :=
  (v.fittingDegree_ne_top_iff hsupp).2
    (isTorsion_cotangentSpaceFunctor_obj G (mem_nonZeroDivisors_of_ne_zero hG))

/-- Over a valuation ring of characteristic zero, for `v` infinite only at zero, every finite
locally free commutative group scheme has finite degree. -/
theorem degree_ne_top_of_charZero [CharZero R] (hsupp : ∀ x, v x = ⊤ → x = 0)
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) : degree v G ≠ ⊤ := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (coordinateHopfAlgebra R G) := _root_.Bialgebra.nontrivial R
  exact degree_ne_top v hsupp G (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

end ValuationRing

section AdjoinRoot

variable (hv : ∀ x, 0 ≤ v x) {f : R[X]}
  {G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
  (e : AdjoinRoot f ≃ₐ[R] coordinateHopfAlgebra R G)

include hv

/-- **The degree of a monogenic group scheme.** If the coordinate Hopf algebra of `G` is
`R[T]/(f)`, and the unit section sends `T` to `t₀`, then `deg G = v(f′(t₀))`. -/
theorem degree_eq_of_adjoinRootEquiv :
    degree v G = v (f.derivative.eval
      (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R G) (e (AdjoinRoot.root f)))) :=
  v.fittingDegree_ker_cotangent_of_adjoinRootEquiv hv _ e

/-- If the coordinate Hopf algebra of `G` is `R[T]/(f)` for a monic `f`, the unit section sends `T`
to `t₀`, and `f` splits over a domain `S` with a valuation `w` extending `v`, then `deg G` is the
sum of the valuations of `t₀ - y` over the roots `y` of `f` other than `t₀`, counted with
multiplicity. -/
theorem degree_eq_sum_roots {S : Type*} [CommRing S] [IsDomain S] [DecidableEq S] (i : R →+* S)
    (w : AddValuation S Γ) (hw : ∀ x, w (i x) = v x) (hf : f.Monic) (hs : (f.map i).Splits) :
    let t₀ := i (Bialgebra.counitAlgHom R (coordinateHopfAlgebra R G) (e (AdjoinRoot.root f)))
    degree v G = (((f.map i).roots.erase t₀).map (fun y ↦ w (t₀ - y))).sum :=
  v.fittingDegree_ker_cotangent_eq_sum_roots hv _ e i w hw hf hs

end AdjoinRoot

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

namespace TauCeti

open FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

variable {R : Type u} [CommRing R] {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
  (v : AddValuation R Γ)

/-- **A finite constant group scheme has degree zero.** Its coordinate algebra, the algebra of
functions on the group, is étale, so its conormal module vanishes. -/
@[simp]
theorem ConstantGroup.degree_finiteLocallyFreeGroupScheme (hv : ∀ x, 0 ≤ v x) (G : Type u)
    [CommGroup G] [Finite G] :
    degree v (ConstantGroup.finiteLocallyFreeGroupScheme R G) = 0 := by
  rw [← degree_congr v (ConstantGroup.finiteLocallyFreeGroupSchemeIso R G), degree_functor_obj]
  exact v.fittingDegree_eq_zero_of_subsingleton hv

/-- **The degree of `μₙ` is `v(n)`.** Its conormal module is `R ⧸ (n)`. In particular, for `v`
normalised by `v(p) = 1`, `deg μ_{pᵏ} = k`. -/
@[simp]
theorem DiagonalizableGroup.degree_finiteLocallyFreeGroupScheme_zmod {R : Type} [CommRing R]
    (v : AddValuation R Γ) (hv : ∀ x, 0 ≤ v x) (n : ℕ) [NeZero n] :
    degree v (DiagonalizableGroup.finiteLocallyFreeGroupScheme R
      (FGCommGrpCat.of (Multiplicative (ZMod n)))) = v (n : R) := by
  rw [← degree_congr v (DiagonalizableGroup.finiteLocallyFreeGroupSchemeIso R _),
    degree_functor_obj]
  exact RootsOfUnityGroup.fittingDegree_cotangentSpace n v hv

end TauCeti
