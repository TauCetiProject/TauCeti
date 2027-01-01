/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange
import TauCeti.Algebra.Group.OneParameterGauss
import TauCeti.Algebra.Ring.Card
import TauCeti.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# A reductivity criterion for groups with a system of root groups

Let `G` be an affine group scheme of finite type over a commutative ring `R`, with a split maximal
torus `T` and a system of root groups `x_i : 𝔾ₐ → G` for a reduced root datum `P`. This file proves
that `G` is a reductive group scheme exactly when it is smooth with connected geometric fibres. The
proof compares the weight decompositions of Lie algebras under the torus; it does not use the
classification of reductive groups.

Let `U` be a smooth connected normal unipotent subgroup of a geometric fibre `G_k`, and let
`Q = G_k / U`. The torus `T_k` embeds into `Q`. No `x_i` becomes trivial in `Q`: otherwise the
relation between `x_i` and `x_{-i}` would make the coroot `α_i^∨` trivial in `Q`, hence in `G_k`,
but `α_i^∨(c)` acts on `x_i` by `c²`. So `𝔾ₐ → Q` is a nontrivial homomorphism on which `T_k` acts
through `α_i`. The weights of `Lie Q` are among `1` and the roots, and in a reduced root datum no
multiple `n α_i` with `n ≥ 2` is one of these. Hence the differential of `𝔾ₐ → Q` is injective.
Comparing weight spaces, `Lie G_k → Lie Q` is injective. So `Lie U = 0`, and `U` is trivial.

The root datum has to be reduced. In characteristic `2`, let `V` be the standard representation of
`SL₂`. The group `SL₂ ⋉ V` is smooth and connected, but not reductive. It has a system of root
groups for the root datum with roots `±1`, `±2` and coroots `±2`, `±1`: the root groups of `±2` are
those of `SL₂`, and the root groups of `±1` are the images of those of `PGL₂` under a homomorphism
`PGL₂ → SL₂ ⋉ V` that lifts the isogeny `PGL₂ → SL₂` through which the Frobenius of `SL₂` factors.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.reductiveCommHopfAlgPropertyOver_iff`: a group with a system
  of root groups for a reduced root datum is reductive if and only if it is smooth with connected
  geometric fibres.
* `TauCeti.SplitMaximalTorus.RootGroups.unipotentRadicalDefiningIdeal_eq_augmentation`: over a
  field, a group with a system of root groups for a reduced root datum has trivial unipotent
  radical.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XIX, 1.6 and 2.7 (reductive
  group schemes), and Exposé XXII, Définition 1.13 (splittings).
* B. Conrad, *Reductive group schemes*, Definition 3.1.1 and Theorem 5.1.13.
* J. S. Milne, *Algebraic Groups* (2017), §§19.b and 21.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {ι : Type v} {Y : Type w} [AddCommGroup Y] {r : ℕ}

/-- Let `T` be a split maximal torus of a group `G` over a field, and let `x i : 𝔾ₐ → G` be
homomorphisms on which `T` acts through the roots of a reduced root datum, such that `Lie G` is
spanned by `Lie T` and the images of the `Lie 𝔾ₐ`. Let `G → Q` be a quotient map with smooth kernel
that restricts to a closed immersion of `T` and to a nontrivial homomorphism on every `x i`. Then
`Lie G → Lie Q` is injective. -/
private theorem dualCotangentMap_injective_of_forall_ne {k : Type u} [Field k]
    {G Q : CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
    (T : SplitMaximalTorus k G r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) [P.IsReduced]
    {x : ι → G →ₐc[k] SymmetricAlgebra k k}
    (hx : ∀ i, (x i).HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i)))
    (hspan : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤)
    (p : Q ⟶ G) (hp : Function.Injective p.hom)
    [Algebra.Smooth k (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p))]
    (hT : Function.Surjective (p ≫ T.coordinateMap).hom)
    (hne : ∀ i, (x i).comp p.hom ≠
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q)) :
    Function.Injective (Derivation.dualCotangentMap p.hom) := by
  have := CommHopfAlgCat.finiteType_of_injective p hp
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let π := (p ≫ T.coordinateMap).hom
  have hπ : π = T.coordinateMap.hom.comp p.hom := CommHopfAlgCat.hom_comp ..
  have hsurj : Function.Surjective (Derivation.dualCotangentMap p.hom) := by
    rw [Derivation.dualCotangentMap_eq_dualMap]
    exact LinearMap.dualMap_surjective_of_injective <|
      (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p
        (p.faithfullyFlat_of_injective hp)).cotangentSpaceMap_injective_of_smooth
  have hx' (i) : ((x i).comp p.hom).HasConjugationWeight π (.ofAdd (P.root i)) :=
    hπ ▸ (hx i).comp p.hom
  -- The subspaces `Lie T` and `Lie 𝔾ₐ` of `Lie G`, indexed together, and their weights.
  let W (o : Option ι) := o.elim (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom))
    fun i ↦ LinearMap.range (Derivation.dualCotangentMap (x i))
  let χ (o : Option ι) : SplitTorus.characterGroup (ULift.{u} (Fin r)) :=
    o.elim 1 fun i ↦ .ofAdd (P.root i)
  have hW : ⨆ o, W o = ⊤ := (iSup_option_elim _ _).trans hspan
  have hWχ : ∀ o, (W o).map (Derivation.dualCotangentMap p.hom) ≤
      Derivation.adjointWeightSpace π (χ o) := by
    refine Option.forall.mpr ⟨?_, fun i ↦ ?_⟩ <;> dsimp only [W, χ, Option.elim]
    · rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp, ← hπ]
      exact π.range_dualCotangentMap_self_le_adjointWeightSpace_one
    · rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp]
      exact (hx' i).range_dualCotangentMap_le
  have hχ : Function.Injective χ := P.option_elim_ofAdd_root_injective
  have hbot (β) (hβ : β ∉ Set.range χ) : Derivation.adjointWeightSpace π β = ⊥ := by
    refine (Derivation.iSup_adjointWeightSpace_eq_top_iff π (· ∈ Set.range χ)).mp ?_ β hβ
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hsurj, ← Submodule.map_top, ← hW,
      Submodule.map_iSup]
    exact iSup_le fun o ↦ (hWχ o).trans (le_iSup₂_of_le (χ o) ⟨o, rfl⟩ le_rfl)
  have hind := (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep
  -- The kernel is the sum of its intersections with the subspaces `W o`.
  rw [← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_iSup_inf_of_map_le _ hW (hind.comp hχ) hWχ, iSup_eq_bot]
  suffices h : ∀ o, Set.InjOn (Derivation.dualCotangentMap p.hom) (W o) from fun o ↦
    (Submodule.eq_bot_iff _).mpr fun y hy ↦ h o hy.2 (W o).zero_mem (hy.1.trans (map_zero _).symm)
  rintro (_ | i) <;> refine Function.Injective.injOn_range ?_ <;>
    rw [← LinearMap.coe_comp, ← Derivation.dualCotangentMap_comp]
  · exact hπ ▸ π.dualCotangentMap_injective_of_surjective hT
  · refine (hx' i).dualCotangentMap_injective (fun n hn ↦ hbot _ ?_) (hne i)
    have : n.AtLeastTwo := ⟨hn⟩
    -- As the root datum is reduced, `n • P.root i` is neither zero nor a root.
    have hpow := ofAdd_nsmul n (P.root i)
    rintro ⟨_ | j, hj⟩ <;> dsimp only [χ, Option.elim] at hj
    · exact (smul_eq_zero.mp (ofAdd_eq_one.mp (hpow.trans hj.symm))).elim
        (Nat.ne_zero_of_lt hn) (P.ne_zero i)
    · exact P.nsmul_notMem_range_root (n := n) (i := i)
        ⟨j, Multiplicative.ofAdd.injective (hj.trans hpow.symm)⟩

namespace RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

variable (k : Type u) [Field k] [Algebra R k]

/-- Let `G_k → Q` be a homomorphism from the fibre over a field `k` that restricts to a closed
immersion of the torus. Then it is nontrivial on every root group: otherwise it would be trivial on
the coroot `α_i^∨`, but `α_i^∨(c)` acts on `x_i` by `c²`. -/
private theorem baseChange_rootHom_comp_ne (i : ι) {Q : CommHopfAlgCat.{u} k}
    (p : Q ⟶ CommHopfAlgCat.baseChange (K := k) H)
    (hT : Function.Surjective ((T.coordinateMap.hom.monoidAlgebraBaseChange k).comp p.hom)) :
    ((gaScalarTensorBialgEquiv (k := R) (K := k)).toBialgHom.comp
      (Bialgebra.TensorProduct.map (BialgHom.id k k) (D.rootHom i).hom)).comp p.hom ≠
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q) := by
  intro h
  -- Compare points in an algebraic closure, since a finite field `k` may have too few units.
  let E := AlgebraicClosure k
  let q : WithConv (H →ₐ[R] E) →* WithConv (Q →ₐ[k] E) :=
    p.hom.mapDomain.comp (AlgHom.baseChangePointsMulEquiv (K := k)).toMonoidHom
  -- On points, the base change of `x_i` is `x_i`, and its composite with `G_k → Q` is trivial.
  have hx : q.comp (D.rootPoints i) = 1 := by
    refine MonoidHom.ext fun a ↦ ?_
    have hbc := BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange (K := k) (D.rootHom i).hom
      (Multiplicative.toAdd a)
    rw [← D.rootPoints_ofAdd, ofAdd_toAdd] at hbc
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hbc, one_apply]
    refine BialgHom.mapDomain_mapDomain_eq_one (fun y ↦ ?_) _
    rw [← BialgHom.comp_apply, h, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply,
      Bialgebra.unitBialgHom_apply]
  have hT' : Function.Surjective
      ((Bialgebra.TensorProduct.map (BialgHom.id k k) T.coordinateMap.hom).comp p.hom) := by
    rw [BialgHom.monoidAlgebraBaseChange_def, BialgHom.comp_assoc, BialgHom.coe_comp] at hT
    exact hT.of_comp_left (EquivLike.injective (MonoidAlgebra.scalarTensorBialgEquiv R k))
  -- On points, the restriction of `G_k → Q` to the torus is injective.
  have hq : Function.Injective (q.comp T.coordinateMap.hom.mapDomain) := by
    rw [MonoidHom.comp_assoc, BialgHom.baseChangePointsMulEquiv_comp_mapDomain,
      ← MonoidHom.comp_assoc, ← BialgHom.mapDomain_comp, MonoidHom.coe_comp]
    exact (BialgHom.mapDomain_injective_of_surjective _ hT').comp (MulEquiv.injective _)
  have hc (c : Eˣ) : T.corootPoints P i c = 1 := by
    have h1 : q (T.corootPoints P i c) = 1 :=
      apply_eq_one_of_map_ofAdd_mul_map_ofAdd_eq (y := q.comp (D.rootPoints (P.reflectionPerm i i)))
        (t := fun c ↦ q (T.corootPoints P i c)) (fun a b c hc ↦ by
          simpa only [map_mul, MonoidHom.comp_apply] using
            congrArg q (D.rootPoints_mul_opposite i a b c hc)) hx c
    obtain ⟨t, ht⟩ : ∃ t, T.corootPoints P i c = T.coordinateMap.hom.mapDomain t :=
      ⟨_, by rw [T.corootPoints_def, T.cocharacter_def, BialgHom.pointsHom_cocharacter]⟩
    rw [ht] at h1 ⊢
    rw [(injective_iff_map_eq_one _).mp hq t h1, map_one]
  obtain ⟨c, hc0, hc2⟩ := exists_ne_zero_sq_ne_one_of_four_le_enatCard (R := E) (by simp)
  have h2 := D.corootPoints_mul_rootPoints i i (Units.mk0 c hc0) 1
  rw [hc, one_mul, mul_one, P.pairing_same, mul_one] at h2
  have h3 : (1 : E) = c ^ 2 := by
    simpa using Multiplicative.ofAdd.injective (D.rootPoints_injective i h2)
  exact hc2 h3.symm

include D in
/-- Let `G` be an affine group of finite type over `R` with projective cotangent space and with a
system of root groups for a reduced root datum. Then a quotient map from a geometric fibre of `G`
with smooth connected unipotent kernel has trivial kernel. -/
private theorem kernelHopfIdeal_eq_augmentation [IsAlgClosed k] [P.IsReduced]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {Q : CommHopfAlgCat.{u} k}
    (p : Q ⟶ CommHopfAlgCat.baseChange (K := k) H) (hp : Function.Injective p.hom)
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
      (CommHopfAlgCat.kernelHopfIdeal p))) :
    CommHopfAlgCat.kernelHopfIdeal p = HopfIdeal.augmentation k _ := by
  have := CommHopfAlgCat.finiteType_of_injective p hp
  have hT : Function.Surjective (p ≫ (T.baseChange k).coordinateMap).hom := by
    have h : Function.Surjective
        (p ≫ CommHopfAlgCat.mkQuotient _ (T.baseChange k).definingIdeal).hom :=
      FiniteTypeCommHopfAlgCat.comp_mkQuotient_surjective_of_groupLikeSpanned
        (G := FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
        (Q := FiniteTypeCommHopfAlgCat.of k Q) p hU
        (T.baseChange k).splitTorus_quotient.groupLikeSpanned
    rw [definingIdeal_eq_kerOfSurjective] at h
    rw [← CommHopfAlgCat.Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom
      (T.baseChange k).coordinateMap (T.baseChange k).surjective, ← Category.assoc]
    exact CommHopfAlgCat.comp_iso_hom_surjective h _
  have : Algebra.Smooth k (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.kernelHopfIdeal p)) :=
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hU).1
  have hπ : (T.baseChange k).coordinateMap.hom = T.coordinateMap.hom.monoidAlgebraBaseChange k :=
    BialgHom.ext fun y ↦ by
      rw [baseChange_coordinateMap, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_baseChangeMap,
        BialgHom.monoidAlgebraBaseChange_def, BialgHom.comp_apply, BialgHom.comp_apply,
        DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
        BialgEquiv.coe_toBialgHom]
  refine p.kernelHopfIdeal_eq_augmentation_of_dualCotangentMap_injective hconn
    (dualCotangentMap_injective_of_forall_ne (T.baseChange k) P
      (x := fun i ↦ (gaScalarTensorBialgEquiv (k := R) (K := k)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id k k) (D.rootHom i).hom))
      (fun i ↦ ?_) ?_ p hp hT fun i ↦ D.baseChange_rootHom_comp_ne k i p <| by
        rwa [CommHopfAlgCat.hom_comp, hπ] at hT)
  · rw [hπ]
    exact (D.hasConjugationWeight i).baseChange k
  · have h := Derivation.range_dualCotangentMap_baseChange_sup_iSup_eq_top k
      D.range_sup_iSup_range_eq_top
    rw [hπ, BialgHom.monoidAlgebraBaseChange_def]
    simpa only [Derivation.dualCotangentMap_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (BialgEquiv.dualCotangentMap_bijective _).2)] using h

include D in
/-- Let `G` be an affine group of finite type over `R` with projective cotangent space and with a
system of root groups for a reduced root datum. Then every geometric fibre of `G` has trivial
unipotent radical. The fibre need not be connected. -/
private theorem unipotentRadicalDefiningIdeal_baseChange_eq_augmentation [IsAlgClosed k]
    [P.IsReduced] [Module.Projective R (Bialgebra.CotangentSpace R H)] :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := k) (FiniteTypeCommHopfAlgCat.of R H)) =
      HopfIdeal.augmentation k _ := by
  refine (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff _).mpr
    fun I hI ↦ ?_
  have h := D.kernelHopfIdeal_eq_augmentation k (CommHopfAlgCat.coinvariantsι hI.isNormal)
    (CommHopfAlgCat.hopfSubalgebraι_injective hI.isNormal.isHopfSubalgebra_coinvariants)
  rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h
  exact h hI.geometricallyConnected hI.smoothUnipotent

open FiniteTypeCommHopfAlgCat in
/-- **A group over a field with root groups has trivial unipotent radical.** Here `G` is an affine
group of finite type over a field `k` with a system of root groups for a reduced root datum. The
group `G` need not be connected, and `k` need not be perfect. -/
theorem unipotentRadicalDefiningIdeal_eq_augmentation {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r}
    {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced] (D : T.RootGroups P) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal (FiniteTypeCommHopfAlgCat.of k H) =
      HopfIdeal.augmentation k _ :=
  unipotentRadicalDefiningIdeal_eq_augmentation_of_baseChange_eq_augmentation
    (K := AlgebraicClosure k)
    (D.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation (AlgebraicClosure k))

include D in
/-- **A group with a system of root groups is reductive exactly when it is smooth with connected
geometric fibres.** Here `G` is an affine group scheme of finite type over a commutative ring, and
the root datum is reduced. -/
theorem reductiveCommHopfAlgPropertyOver_iff [P.IsReduced] :
    reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H) ↔
      Algebra.Smooth R H ∧ ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
        geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.baseChange (K := k) H) := by
  refine (TauCeti.reductiveCommHopfAlgPropertyOver_iff R _).trans ⟨fun h ↦
    ⟨h.1, fun k _ _ _ ↦ (h.2 k).geometricallyConnected⟩, fun ⟨hs, hconn⟩ ↦ ⟨hs, fun k _ _ _ ↦ ?_⟩⟩
  exact (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k _).mpr
    ⟨inferInstanceAs (Algebra.Smooth k (k ⊗[R] H)), hconn k,
      D.unipotentRadicalDefiningIdeal_baseChange_eq_augmentation k⟩

end RootGroups

end TauCeti.SplitMaximalTorus
