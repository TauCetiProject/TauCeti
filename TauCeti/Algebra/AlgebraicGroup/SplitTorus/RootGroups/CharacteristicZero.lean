/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CharacteristicZero
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Lie
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder

/-!
# Root groups in characteristic zero

Let `G` be an affine group of finite type over a field of characteristic zero, with a split maximal
torus `T`. A vector `X` of `Lie G` of nonzero weight `α` for `T` is nilpotent in every
representation of `G`, because a rational point of `T` multiplies it by a scalar that is not a root
of unity. So `X` integrates to a homomorphism `x(a) = exp(a X)` from `𝔾ₐ` to `G`, and this is the
only homomorphism of weight `α` whose differential sends the unit tangent vector to `X`.

This determines the systems of root groups `x_i : 𝔾ₐ → G` for a root datum `P` on the characters of
`T` (`TauCeti.SplitMaximalTorus.RootGroups`) through their root vectors `X_i`. A system is
determined by the `X_i`. Vectors `X_i` belong to a system exactly when `X_i` has weight `α_i`, the
bracket `[X_i, X_{-i}]` is the coroot vector `H_i`, and the `X_i` span `Lie G` together with
`Lie T`. The relation between `x_i`, `x_{-i}` and the coroot `α_i^∨` follows from the bracket, since
the three vectors form an `sl₂`-triple. If `G` is reductive and every nontrivial weight of `T` on
`Lie G` is a root of `P`, the last condition is automatic.

## Main results

* `TauCeti.SplitMaximalTorus.existsUnique_hasConjugationWeight`: a vector of nonzero weight is the
  tangent vector of a unique homomorphism from `𝔾ₐ` of the same weight.
* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_rootVector_eq_iff`: the families of root
  vectors of systems of root groups, each of which belongs to a unique system.
* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_rootVector_eq_iff_of_reductive`: the same for
  a reductive group, without the spanning condition.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Théorème 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), §4.1 and §5.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.11.
-/

public section

open CategoryTheory Module TauCeti.AdditiveGroup

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **Integration of root vectors.** Let `T` be a split maximal torus of an affine group `G` over a
field of characteristic zero. A vector `X` of `Lie G` of nonzero weight `α` is the tangent vector of
exactly one homomorphism `x : 𝔾ₐ → G` with `t x(a) t⁻¹ = x(α(t) a)`. -/
theorem existsUnique_hasConjugationWeight (T : SplitMaximalTorus k H r)
    {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {X : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hX : Derivation.cotangentLinearEquiv.symm X ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α)) :
    ∃! x : H ⟶ AdditiveGroup.coordinateHopfAlgebra k,
      x.hom.HasConjugationWeight T.coordinateMap.hom (.ofAdd α) ∧
        derivationComp (B := k) x.hom (gaTangentLinearEquiv.symm 1) = X := by
  -- A rational point of `T` at which `α` is a nontrivial power of `2`.
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hα
  let χ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* kˣ :=
    (zpowersHom kˣ (Units.mk0 2 two_ne_zero)).comp
      (FunLike.evalAddMonoidHom (ULift.{u} (Fin r) →₀ ℤ) i).toMultiplicative
  let t : WithConv (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[k] k) :=
    WithConv.toConv (DiagonalizableGroup.point χ)
  have ht : t.ofConv (MonoidAlgebra.single (.ofAdd α) 1) = 2 ^ α i := by
    simp [t, χ]
  have hfin : ¬IsOfFinOrder ((2 : k) ^ α i) := fun h ↦ by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_zpow_eq_one.mp h
    exact not_isOfFinOrder_ofNat (R := k) (n := 2) (isOfFinOrder_iff_zpow_eq_one.mpr
      ⟨α i * m, mul_ne_zero hi hm, by rwa [zpow_mul]⟩)
  have hAd := (Derivation.adDerivation_mapDomain_of_mem_adjointWeightSpace T.coordinateMap.hom t
    hX).trans (congrArg (· • X) ht)
  let : Algebra ℚ H := ((algebraMap k H).comp (algebraMap ℚ k)).toAlgebra
  let x := Bialgebra.expPointBialgHom X
    (Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul hfin hAd)
  have hx : derivationComp (B := k) x (gaTangentLinearEquiv.symm 1) = X :=
    Bialgebra.derivationComp_expPointBialgHom ..
  refine ⟨CommHopfAlgCat.ofHom x, ⟨?_, hx⟩, fun y hy ↦ CommHopfAlgCat.Hom.ext ?_⟩
  · exact BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace.mpr (hx.symm ▸ hX)
  · exact BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one.mpr (hy.2.trans hx.symm)

namespace RootGroups

variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- Root vectors whose opposite brackets are the coroot vectors form `sl₂`-triples. -/
private theorem isSl2Triple_of_lie_eq {X : ι → Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hX : ∀ i, Derivation.cotangentLinearEquiv.symm (X i) ∈
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)))
    (hlie : ∀ i, ⁅X i, X (P.reflectionPerm i i)⁆ = T.corootVector P i) (i : ι) :
    IsSl2Triple (T.corootVector P i) (X i) (X (P.reflectionPerm i i)) :=
  T.isSl2Triple_corootVector P two_ne_zero (hX i)
    (by simpa only [P.root_reflectionPerm, P.reflection_apply_self] using
      hX (P.reflectionPerm i i)) (hlie i)

/-- **The root vectors of systems of root groups.** Over a field of characteristic zero, vectors
`X_i` of `Lie G` are the root vectors of a system of root groups for `P`, which is then unique,
exactly when `X_i` has weight `α_i`, the bracket `[X_i, X_{-i}]` is the coroot vector `H_i`, and
`Lie G` is spanned by `Lie T` and the `X_i`. -/
theorem existsUnique_rootVector_eq_iff {X : ι → Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∃! D : T.RootGroups P, D.rootVector = X) ↔
      (∀ i, Derivation.cotangentLinearEquiv.symm (X i) ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) ∧
      (∀ i, ⁅X i, X (P.reflectionPerm i i)⁆ = T.corootVector P i) ∧
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
        Submodule.span k (Set.range fun i ↦ Derivation.cotangentLinearEquiv.symm (X i)) = ⊤ := by
  constructor
  · rintro ⟨D, rfl, -⟩
    refine ⟨D.cotangentLinearEquiv_symm_rootVector_mem, fun i ↦ ?_, ?_⟩
    · rw [corootVector_def, rootVector_def, rootVector_def, D.lie_rootVector_opposite]
    · rw [← D.range_sup_iSup_range_eq_top, Submodule.span_range_eq_iSup]
      simp only [range_dualCotangentMap_eq_span, rootVector_def]
  · rintro ⟨hX, hlie, hspan⟩
    have t := isSl2Triple_of_lie_eq hX hlie
    choose x hx using fun i ↦
      (T.existsUnique_hasConjugationWeight (P.ne_zero i) (hX i)).exists
    refine existsUnique_of_exists_of_unique ⟨{
      rootHom := x
      rootHom_surjective := fun i ↦ BialgHom.surjective_of_derivationComp_ne_zero
        ((hx i).2.symm ▸ (t i).e_ne_zero)
      hasConjugationWeight := fun i ↦ (hx i).1
      range_sup_iSup_range_eq_top := ?_
      mapDomain_mul_opposite := fun i A _ _ ↦ ?_ },
      funext fun i ↦ (rootVector_def _ i).trans (hx i).2⟩ fun D D' h h' ↦ ?_
    · rw [← hspan, Submodule.span_range_eq_iSup]
      simp only [range_dualCotangentMap_eq_span, (hx _).2]
    · have t' := t i
      rw [corootVector_def, ← (hx i).2, ← (hx (P.reflectionPerm i i)).2] at t'
      simpa only [corootPoints_def] using
        BialgHom.hasOppositeRootRelation_one_iff.mp (t'.hasOppositeRootRelation A)
    · refine RootGroups.ext (funext fun i ↦ CommHopfAlgCat.hom_ext ?_)
      exact BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one.mpr <| by
        simpa only [rootVector_def] using congrFun (h.trans h'.symm) i

/-- **Root groups of a reductive group with given root vectors.** Let `P` be a root datum on the
characters of `T` such that every nontrivial weight of `T` on `Lie G` is a root of `P`. Over a field
of characteristic zero, vectors `X_i` are the root vectors of a system of root groups for `P`, which
is then unique, exactly when `X_i` has weight `α_i` and `[X_i, X_{-i}]` is the coroot vector
`H_i`. -/
theorem existsUnique_rootVector_eq_iff_of_reductive
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom ⊆
      Set.range fun i ↦ .ofAdd (P.root i))
    {X : ι → Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∃! D : T.RootGroups P, D.rootVector = X) ↔
      (∀ i, Derivation.cotangentLinearEquiv.symm (X i) ∈
        Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) ∧
      ∀ i, ⁅X i, X (P.reflectionPerm i i)⁆ = T.corootVector P i := by
  refine existsUnique_rootVector_eq_iff.trans <| and_congr_right fun hX ↦
    and_iff_left_of_imp fun hlie ↦ top_unique ?_
  rw [← Derivation.sup_iSup_adjointWeightSpace_eq_top T.coordinateMap.hom]
  refine sup_le_sup (fun x hx ↦ ?_) (iSup₂_le fun α hα x hx ↦ ?_)
  · rwa [T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH,
      BialgHom.range_tangentVector] at hx
  · obtain ⟨i, rfl⟩ := hroots hα
    obtain ⟨c, rfl⟩ := T.exists_smul_eq_of_mem_adjointWeightSpace hH (P.ne_zero i) (hX i)
      (by simpa using (isSl2Triple_of_lie_eq hX hlie i).e_ne_zero) hx
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)

end RootGroups

end TauCeti.SplitMaximalTorus
