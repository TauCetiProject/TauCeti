/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Connected.Generated
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Cotangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange.Range
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Commutative
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Diagonalizable
import TauCeti.Algebra.DirectSum.Module
import TauCeti.Algebra.Group.OneParameterGauss

/-!
# Groups with a system of root groups are reductive

Let `G` be an affine group scheme of finite type over a commutative ring `R`, with a split maximal
torus `T` and a system of root groups `x_i : 𝔾ₐ → G` for a reduced root datum `P`. This file proves
that `G` is a reductive group scheme exactly when it is smooth with connected geometric fibres. No
classification and no representation theory is used.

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
* `TauCeti.SplitMaximalTorus.RootGroups.connectedSpace_baseChange_of_vanishingIdeal_eq_bot`: the
  fibre `G_E` over a field `E` is connected if the points of the torus and of the root groups over
  `E` generate a Zariski dense subgroup.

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
    {G Q : CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] [Algebra.FiniteType k Q]
    (T : SplitMaximalTorus k G r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) [P.IsReduced]
    {x : ι → G →ₐc[k] SymmetricAlgebra k k}
    (hx : ∀ i, (x i).HasConjugationWeight T.coordinateMap.hom (.ofAdd (P.root i)))
    (hspan : LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) ⊔
      ⨆ i, LinearMap.range (Derivation.dualCotangentMap (x i)) = ⊤)
    (p : Q ⟶ G) (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    [Algebra.Smooth k (CommHopfAlgCat.quotient G (CommHopfAlgCat.kernelHopfIdeal p))]
    (hT : Function.Surjective (p ≫ T.coordinateMap).hom)
    (hne : ∀ i, (x i).comp p.hom ≠
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q)) :
    Function.Injective (Derivation.dualCotangentMap p.hom) := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let := Classical.decEq (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let π := (p ≫ T.coordinateMap).hom
  have hπ : π = T.coordinateMap.hom.comp p.hom := CommHopfAlgCat.hom_comp ..
  have hsurj : Function.Surjective (Derivation.dualCotangentMap p.hom) := by
    rw [Derivation.dualCotangentMap_eq_dualMap]
    exact LinearMap.dualMap_surjective_of_injective <|
      (CommHopfAlgCat.isShortExact_mkQuotient_kernelHopfIdeal p
        hp).cotangentSpaceMap_injective_of_smooth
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
      simpa only [BialgHom.id_comp] using
        π.range_dualCotangentMap_le_adjointWeightSpace_one (.id k _)
    · rw [← LinearMap.range_comp, ← Derivation.dualCotangentMap_comp]
      exact (hx' i).range_dualCotangentMap_le
  have hχ : Function.Injective χ := Option.injective_iff.mpr
    ⟨Multiplicative.ofAdd.injective.comp P.root.injective, by
      rintro ⟨i, hi⟩
      exact P.ne_zero i (Multiplicative.ofAdd.injective hi)⟩
  have hbot (β) (hβ : β ∉ Set.range χ) : Derivation.adjointWeightSpace π β = ⊥ := by
    refine (Derivation.iSup_adjointWeightSpace_eq_top_iff π (· ∈ Set.range χ)).mp ?_ β hβ
    rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hsurj, ← Submodule.map_top, ← hW,
      Submodule.map_iSup]
    exact iSup_le fun o ↦ (hWχ o).trans (le_iSup₂_of_le (χ o) ⟨o, rfl⟩ le_rfl)
  have hind := (Derivation.isInternal_adjointWeightSpace π).submodule_iSupIndep
  refine LinearMap.injective_of_iSupIndep_map _ hW ((hind.comp hχ).mono hWχ) ?_
  rintro (_ | i) <;> refine Function.Injective.injOn_range ?_ <;>
    rw [← LinearMap.coe_comp, ← Derivation.dualCotangentMap_comp]
  · exact hπ ▸ π.dualCotangentMap_injective_of_surjective hT
  · refine (hx' i).dualCotangentMap_injective (fun n hn ↦ hbot _ ?_) (hne i)
    have : n.AtLeastTwo := ⟨hn⟩
    rintro ⟨_ | j, hj⟩
    · exact (smul_eq_zero.mp (congrArg Multiplicative.toAdd hj.symm : n • P.root i = 0)).elim
        (Nat.ne_zero_of_lt hn) (P.ne_zero i)
    · exact P.nsmul_notMem_range_root (n := n) (i := i) ⟨j, congrArg Multiplicative.toAdd hj⟩

namespace RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- **A group whose points are generated by the torus and the root groups is connected.** Let `E` be
a field over `R`. If the points of `T` and of the root groups with values in `E` generate a Zariski
dense subgroup of `G_E`, then `G_E` is connected. For infinite `E` and projective cotangent space
the converse is `RootGroups.vanishingIdeal_map_baseChangePointsMulEquiv_eq_bot`. -/
theorem connectedSpace_baseChange_of_vanishingIdeal_eq_bot (E : Type*) [Field E] [Algebra R E]
    (h : HopfIdeal.vanishingIdeal (((T.coordinateMap.hom.mapDomain (A := E)).range ⊔
      ⨆ i, (D.rootPoints (A := E) i).range).map
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := E) (A := H) (R := E)).toMonoidHom) = ⊥) :
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)) := by
  refine HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace (k := E).mp
    (HopfIdeal.eq_bot_of_le_quotientPointsSubgroup h ?_)
  have hle {L : Type u} [CommRing L] [HopfAlgebra R L] [ConnectedSpace (PrimeSpectrum (E ⊗[R] L))]
      (φ : H →ₐc[R] L) : (φ.mapDomain (A := E)).range.map
        (AlgHom.baseChangePointsMulEquiv (k := R) (K := E)).toMonoidHom ≤
      CommHopfAlgCat.quotientPointsSubgroup (CommHopfAlgCat.of E (E ⊗[R] H))
        (HopfAlgebra.identityComponentHopfIdeal (k := E)) (CommAlgCat.of E E) := by
    rw [MonoidHom.map_range, BialgHom.baseChangePointsMulEquiv_comp_mapDomain,
      ← MonoidHom.map_range]
    exact (Subgroup.map_le_range _ _).trans
      (CommHopfAlgCat.range_mapDomain_le_quotientPointsSubgroup_identityComponentHopfIdeal _)
  have hT : ConnectedSpace
      (PrimeSpectrum (E ⊗[R] MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (MonoidAlgebra.scalarTensorBialgEquiv
      (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) R E).toAlgEquiv.toRingEquiv).connectedSpace_iff
        |>.mpr inferInstance
  have hG : ConnectedSpace (PrimeSpectrum (E ⊗[R] SymmetricAlgebra R R)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (gaScalarTensorBialgEquiv (k := R) (K := E)).toAlgEquiv.toRingEquiv).connectedSpace_iff
        |>.mpr inferInstance
  simp_rw [D.range_rootPoints, Subgroup.map_sup, Subgroup.map_iSup]
  exact sup_le (hle _) (iSup_le fun i ↦ hle _)

variable (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k]

/-- Let `G_k → Q` be a homomorphism from a geometric fibre that restricts to a closed immersion of
the torus. Then it is nontrivial on every root group: otherwise it would be trivial on the coroot
`α_i^∨`, but `α_i^∨(c)` acts on `x_i` by `c²`. -/
private theorem baseChange_rootHom_comp_ne (i : ι) {Q : CommHopfAlgCat.{u} k}
    (p : Q ⟶ CommHopfAlgCat.baseChange (K := k) H)
    (hT : Function.Surjective (p ≫ (T.baseChange k).coordinateMap).hom) :
    ((gaScalarTensorBialgEquiv (k := R) (K := k)).toBialgHom.comp
      (Bialgebra.TensorProduct.map (BialgHom.id k k) (D.rootHom i).hom)).comp p.hom ≠
      (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q) := by
  classical
  intro h
  let q : WithConv (H →ₐ[R] k) →* WithConv (Q →ₐ[k] k) :=
    p.hom.mapDomain.comp (AlgHom.baseChangePointsMulEquiv (K := k)).toMonoidHom
  have hx : q.comp (D.rootPoints i) = 1 := by
    refine MonoidHom.ext fun a ↦ ?_
    rw [← ofAdd_toAdd a, MonoidHom.comp_apply, D.rootPoints_ofAdd, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, ← BialgHom.mapDomain_gaPointsMulEquiv_symm_baseChange,
      ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, h,
      BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, one_apply]
  have hT' : Function.Surjective
      ((Bialgebra.TensorProduct.map (BialgHom.id k k) T.coordinateMap.hom).comp p.hom) := by
    rw [baseChange_coordinateMap, ← Category.assoc] at hT
    simpa using CommHopfAlgCat.comp_iso_hom_surjective hT
      (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R k _).symm
  have hc (c : kˣ) : T.corootPoints P i c = 1 := by
    have h1 : q (T.corootPoints P i c) = 1 :=
      apply_eq_one_of_map_ofAdd_mul_map_ofAdd_eq (y := q.comp (D.rootPoints (P.reflectionPerm i i)))
        (t := fun c ↦ q (T.corootPoints P i c)) (fun a b c hc ↦ by
          simpa only [map_mul, MonoidHom.comp_apply] using
            congrArg q (D.rootPoints_mul_opposite i a b c hc)) hx c
    obtain ⟨t, ht⟩ : ∃ t, T.corootPoints P i c = T.coordinateMap.hom.mapDomain t :=
      ⟨_, by rw [T.corootPoints_def, T.cocharacter_def, BialgHom.pointsHom_cocharacter]⟩
    rw [ht, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      BialgHom.baseChangePointsMulEquiv_mapDomain, ← MonoidHom.comp_apply,
      ← BialgHom.mapDomain_comp] at h1
    have h2 := BialgHom.mapDomain_injective_of_surjective _ hT' (h1.trans (map_one _).symm)
    rw [ht, (MulEquiv.map_eq_one_iff _).mp h2, map_one]
  obtain ⟨c, hc'⟩ : ∃ c : k, c ∉ ({0, 1, -1} : Finset k) := Infinite.exists_notMem_finset _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
  have h2 := D.corootPoints_mul_rootPoints i i (Units.mk0 c hc'.1) 1
  rw [hc, one_mul, mul_one, P.pairing_same, mul_one] at h2
  have h3 : (1 : k) = c ^ 2 := by
    simpa using Multiplicative.ofAdd.injective (D.rootPoints_injective i h2)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (h3.symm.trans (one_pow 2).symm)).elim hc'.2.1 hc'.2.2

include D in
/-- A quotient map from a geometric fibre with smooth connected unipotent kernel has trivial kernel,
if the group has a system of root groups for a reduced root datum. -/
private theorem kernelHopfIdeal_eq_augmentation [P.IsReduced]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {Q : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k Q] (p : Q ⟶ CommHopfAlgCat.baseChange (K := k) H)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))
    (hU : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
      (CommHopfAlgCat.kernelHopfIdeal p))) :
    CommHopfAlgCat.kernelHopfIdeal p = HopfIdeal.augmentation k _ := by
  have hT : Function.Surjective (p ≫ (T.baseChange k).coordinateMap).hom := by
    have h := FiniteTypeCommHopfAlgCat.comp_mkQuotient_surjective_of_groupLikeSpanned
      (G := FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H))
      (Q := FiniteTypeCommHopfAlgCat.of k Q) p hU
      (T.baseChange k).splitTorus_quotient.groupLikeSpanned
    have h' : CommHopfAlgCat.mkQuotient _ (T.baseChange k).definingIdeal ≫
        ((ObjectProperty.ι _).mapIso (T.baseChange k).coordinateIso).hom =
          (T.baseChange k).coordinateMap :=
      congrArg (·.hom) (T.baseChange k).mkQuotient_comp_coordinateIso_hom
    rw [← h', ← Category.assoc]
    exact CommHopfAlgCat.comp_iso_hom_surjective h _
  have : Algebra.Smooth k (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.kernelHopfIdeal p)) :=
    ((smoothUnipotentCommHopfAlgProperty_iff k _).mp hU).1
  have hπ : (T.baseChange k).coordinateMap.hom = T.coordinateMap.hom.monoidAlgebraBaseChange k :=
    BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext_ring <| AlgHom.ext fun _ ↦ by simp
  refine CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_dualCotangentMap_injective p hconn
    (dualCotangentMap_injective_of_forall_ne (T.baseChange k) P
      (x := fun i ↦ (gaScalarTensorBialgEquiv (k := R) (K := k)).toBialgHom.comp
        (Bialgebra.TensorProduct.map (BialgHom.id k k) (D.rootHom i).hom))
      (fun i ↦ ?_) ?_ p hp hT fun i ↦ D.baseChange_rootHom_comp_ne k i p hT)
  · rw [hπ]
    exact (D.hasConjugationWeight i).baseChange k
  · have h := Derivation.range_dualCotangentMap_baseChange_sup_iSup_eq_top k
      D.range_sup_iSup_range_eq_top
    rw [hπ, BialgHom.monoidAlgebraBaseChange_def]
    simpa only [Derivation.dualCotangentMap_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (BialgEquiv.dualCotangentMap_bijective _).2)] using h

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
  refine (reductiveCommHopfAlgProperty_iff_unipotentRadicalDefiningIdeal_eq_augmentation k _).mpr
    ⟨inferInstanceAs (Algebra.Smooth k (k ⊗[R] H)), hconn k,
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_augmentation_iff _).mpr
        fun I hI ↦ ?_⟩
  have := hI.isNormal.finiteType_coinvariants
  have h := D.kernelHopfIdeal_eq_augmentation k (CommHopfAlgCat.coinvariantsι hI.isNormal)
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hI.isNormal)
  rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι] at h
  exact h hI.geometricallyConnected hI.smoothUnipotent

end RootGroups

end TauCeti.SplitMaximalTorus
