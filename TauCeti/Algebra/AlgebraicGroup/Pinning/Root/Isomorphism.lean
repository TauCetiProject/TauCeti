/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Base.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.RootGroups
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Hom
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The isomorphism theorem for pinned groups with root groups

Let `(G, T, B, (X_α))` and `(G', T', B', (X'_α))` be pinned reductive groups over a ring `R` with
connected spectrum. The isomorphism theorem says that every isomorphism of their based root data is
induced by exactly one isomorphism of the pinned groups. Over a field of characteristic zero this is
`TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`. This file proves
it over a Noetherian domain `R` of characteristic zero, such as `ℤ`, and over every `R`-algebra `S`
with connected spectrum, for the base changes of groups over `R`. So the residue characteristics of
`R` and the characteristic of `S` are arbitrary. The hypothesis is that `T` and `T'` have systems of
root groups `x_i : 𝔾ₐ → G` over `R` (`TauCeti.SplitMaximalTorus.RootGroups`), as in the split groups
of Chevalley. It is not proved here that every split group has one.

The proof has two steps.

* Let `R → S` be injective with `R` Noetherian. Then an isomorphism `G_S ≅ G'_S` of pinned groups is
  the base change of an isomorphism `G ≅ G'`. It is given over `R` on the maximal torus. On the root
  group of a simple root `α` it is `x_α(t) ↦ x'_α(c t)`, where the scalar `c` is a unit of `R`,
  since `X_α` and the root vector of `x_α` are both bases of the root space of `α` over `R`. By
  `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_map_eq_of_rootVector` it is given over `R` on
  the whole group.
* This applies to the fraction field `S` of a domain `R` of characteristic zero, where the
  isomorphism exists. Base change then gives it over every `R`-algebra, and there it is unique by
  `TauCeti.Pinning.baseChange_comapOfIso_injective_of_rootGroups`.

As a consequence, the pinned automorphisms of `G_S` are the automorphisms of its based root datum.

An isomorphism of groups is written contravariantly, as an isomorphism `f : H ≅ L` of coordinate
Hopf algebras. That it transports one pinning to the other along an isomorphism `φ` of the character
lattices is written `q.comapOfIso f = p.reindex φ`.

## Main results

* `TauCeti.Pinning.exists_mapIso_eq_of_baseChange_comapOfIso_eq_reindex`: isomorphisms of pinned
  groups descend along injective maps from a Noetherian ring.
* `TauCeti.Pinning.existsUnique_comapOfIso_eq_reindex`: **the isomorphism theorem** over a
  Noetherian domain of characteristic zero.
* `TauCeti.Pinning.existsUnique_baseChange_comapOfIso_eq_reindex`: the isomorphism theorem over
  every algebra with connected spectrum over such a domain.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_bijective_of_rootGroups` and
  `TauCeti.SplitMaximalTorus.RootModel.baseChange_pinnedAutHom_bijective_of_rootGroups`: the group
  of pinned automorphisms is the group of automorphisms of the based root datum, over the same
  bases.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Théorème 4.1 and
  Exposé XXIV, Théorème 1.3.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.Pinning

/-- A pinning is determined by its base change along an injective map. -/
private theorem eq_of_baseChange_eq {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ}
    (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] [FaithfulSMul R S]
    {p q : Pinning R H r} (h : p.baseChange S = q.baseChange S) : p = q := by
  have hS := FaithfulSMul.algebraMap_injective R S
  refine ext_rootVector (SplitMaximalTorus.ext (CommHopfAlgCat.hom_ext
    (BialgHom.monoidAlgebraBaseChange_injective hS ?_))) ?_ fun α hp hq ↦ ?_
  · simpa only [baseChange_torus, SplitMaximalTorus.hom_baseChange_coordinateMap] using
      congrArg (·.torus.coordinateMap.hom) h
  · have hB := congrArg borel h
    rw [baseChange_borel, baseChange_borel] at hB
    have := p.isBorel.smooth
    have := q.isBorel.smooth
    have : Module.Flat R (CommHopfAlgCat.quotient H p.borel) := Algebra.Smooth.flat R _
    have : Module.Flat R (CommHopfAlgCat.quotient H q.borel) := Algebra.Smooth.flat R _
    exact le_antisymm ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff hS).mp hB.le)
      ((CommHopfAlgCat.baseChangeHopfIdeal_le_iff hS).mp hB.ge)
  · have hv := rootVector_congr h α ((p.isSimpleRoot_baseChange_iff S α).mpr hp)
      ((q.isSimpleRoot_baseChange_iff S α).mpr hq)
    rw [baseChange_rootVector, baseChange_rootVector] at hv
    exact Module.Flat.tensorProduct_mk_injective R _ S (LinearEquiv.injective _ hv)

section ConnectedBase

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H L : CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] [Algebra.Smooth R L]
  {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'}
  [AddCommGroup Y'] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} {p : Pinning R H r} {q : Pinning R L r}
  (D : p.torus.RootGroups P) (D' : q.torus.RootGroups Q)

/-- The root vector of a pinning at a simple root is a unit multiple of the root vector of a system
of root groups, compatibly with base change. -/
private theorem exists_unit_baseChange_rootVector {i : ι}
    (hi : p.torus.IsSimpleRoot p.borel (P.root i)) :
    ∃ c : Rˣ, ∀ (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
      (h : (p.baseChange S).torus.IsSimpleRoot (p.baseChange S).borel (P.root i)),
      (p.baseChange S).rootVector ⟨P.root i, h⟩ = algebraMap R S c •
        Derivation.cotangentLinearEquiv.symm ((D.baseChange S).rootVector i) := by
  let a := (p.rootSpaceEquiv ⟨P.root i, hi⟩).trans (D.rootSpaceEquiv i).symm
  refine ⟨a.isUnit_apply_one.unit, fun S _ _ _ h ↦ ?_⟩
  have ha : p.rootVector ⟨P.root i, hi⟩ =
      a 1 • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
    rw [← D.coe_rootSpaceEquiv_apply, rootVector_def, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  have hX := D.coe_baseChange_rootSpaceEquiv_apply S i 1
  rw [SplitMaximalTorus.RootGroups.coe_rootSpaceEquiv_apply, one_smul,
    SplitMaximalTorus.RootGroups.coe_rootSpaceEquiv_apply, one_smul] at hX
  rw [baseChange_rootVector, ha, hX, TensorProduct.tmul_smul, ← algebraMap_smul S, map_smul,
    IsUnit.unit_spec]

/-- Base change does not change the positive roots of a pinning, in terms of root groups. -/
private theorem baseChange_rootVector_mem_iff (S : Type u) [CommRing S] [Algebra R S]
    [Nontrivial S] (i : ι) :
    (D.baseChange S).rootVector i ∈
        (CommHopfAlgCat.baseChangeHopfIdeal (K := S) p.borel).lieSubalgebra ↔
      D.rootVector i ∈ p.borel.lieSubalgebra := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Algebra.Smooth R (H ⧸ p.borel.toIdeal) := p.isBorel.smooth
  rw [← SplitMaximalTorus.RootGroups.isPositiveRoot_root_iff,
    SplitMaximalTorus.isPositiveRoot_baseChange_iff_of_preconnectedSpace S _ p.borel_le_torus,
    D.isPositiveRoot_root_iff]

variable (e : P.Equiv Q)

/-- An isomorphism of pinned groups over `S` matches the simple root vectors of systems of root
groups over `R` up to units of `R` which do not depend on `S` or on the isomorphism. -/
private theorem exists_unit_dualCotangentMap_rootVector {i : ι}
    (hi : p.torus.IsSimpleRoot p.borel (P.root i))
    (hi' : q.torus.IsSimpleRoot q.borel (Q.root (e.indexEquiv i))) :
    ∃ c : Rˣ, ∀ (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
      (f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L),
      (q.baseChange S).comapOfIso f = (p.baseChange S).reindex e.weightEquiv.toAddEquiv →
        Derivation.dualCotangentMap f.hom.hom (Derivation.cotangentLinearEquiv.symm
          ((D'.baseChange S).rootVector (e.indexEquiv i))) = algebraMap R S c •
            Derivation.cotangentLinearEquiv.symm ((D.baseChange S).rootVector i) := by
  obtain ⟨c, hc⟩ := exists_unit_baseChange_rootVector D hi
  obtain ⟨c', hc'⟩ := exists_unit_baseChange_rootVector D' hi'
  refine ⟨c'⁻¹ * c, fun S _ _ _ f hf ↦ ?_⟩
  have h := dualCotangentMap_rootVector_of_comapOfIso_eq_reindex hf
    ⟨_, (q.isSimpleRoot_baseChange_iff S _).mpr hi'⟩
  have hp : (p.baseChange S).rootVector ⟨_, (isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex hf
      _).mpr ((q.isSimpleRoot_baseChange_iff S _).mpr hi')⟩ =
        (p.baseChange S).rootVector ⟨P.root i, (p.isSimpleRoot_baseChange_iff S _).mpr hi⟩ :=
    congrArg _ (Subtype.ext (e.weightEquiv_symm_root i))
  rw [hp, hc, hc', map_smul] at h
  rw [Units.val_mul, map_mul, mul_smul, ← h, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]

/-- The restriction to the torus of an isomorphism of pinned groups over `S`. -/
private theorem coordinateMap_comp_eq
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    {S : Type u} [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)]
    {f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L}
    (hf : (q.baseChange S).comapOfIso f = (p.baseChange S).reindex φ) :
    (q.torus.baseChange S).coordinateMap.hom.comp f.hom.hom =
      ((p.torus.reindex φ).baseChange S).coordinateMap.hom := by
  have h := congrArg (·.torus.coordinateMap.hom) hf
  simpa only [comapOfIso_torus, SplitMaximalTorus.comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp,
    reindex_torus, baseChange_torus, ← SplitMaximalTorus.baseChange_reindex] using h

section Descent

variable [IsNoetherianRing R] {e} (b : P.Base)
  (hb : ∀ i ∈ b.support, p.torus.IsSimpleRoot p.borel (P.root i))

include D D' hb

/-- An isomorphism of pinned groups over `S` is the base change of a homomorphism over `R`. -/
private theorem exists_baseChangeMap_eq_hom
    (hb' : ∀ i ∈ b.support, q.torus.IsSimpleRoot q.borel (Q.root (e.indexEquiv i)))
    {S : Type u} [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] [FaithfulSMul R S]
    {f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L}
    (hf : (q.baseChange S).comapOfIso f = (p.baseChange S).reindex e.weightEquiv.toAddEquiv) :
    ∃ g : H ⟶ L, CommHopfAlgCat.baseChangeMap (K := S) g = f.hom := by
  have := Algebra.Smooth.flat R L
  obtain ⟨g, hg, -⟩ := D.existsUnique_map_eq_of_rootVector D' e S b
    (fun E _ _ _ ↦ q.reductive.connectedSpace_baseChange E) (coordinateMap_comp_eq hf)
    fun i hi ↦ (exists_unit_dualCotangentMap_rootVector D D' e (hb i hi) (hb' i hi)).imp
      fun c hc ↦ hc S f hf
  exact ⟨CommHopfAlgCat.ofHom g, CommHopfAlgCat.hom_ext hg⟩

/-- **Descent of isomorphisms of pinned groups.** Let `R` be a Noetherian ring and let `R → S` be an
injective map, both with connected spectrum. Let `p` and `q` be pinnings of groups over `R` whose
tori have systems of root groups for `P` and `Q`, and let `b` be a base of `P` which consists of
simple roots for `p`. Let `e` be an isomorphism from `P` to `Q`. Then every isomorphism over `S`
which transports `q` to `p` along `e` is the base change of an isomorphism over `R` which does so.
The ring `S` need not be flat over `R`. -/
theorem exists_mapIso_eq_of_baseChange_comapOfIso_eq_reindex {S : Type u} [CommRing S]
    [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] [FaithfulSMul R S]
    {f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L}
    (hf : (q.baseChange S).comapOfIso f = (p.baseChange S).reindex e.weightEquiv.toAddEquiv) :
    ∃ g : H ≅ L, (CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso g = f ∧
      q.comapOfIso g = p.reindex e.weightEquiv.toAddEquiv := by
  have := Algebra.Smooth.flat R L
  have := Algebra.Smooth.flat R H
  have hS := FaithfulSMul.algebraMap_injective R S
  have hb' (i : ι) (hi : i ∈ b.support) : q.torus.IsSimpleRoot q.borel (Q.root (e.indexEquiv i)) :=
    (q.isSimpleRoot_baseChange_iff S _).mp <|
      (isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex hf _).mp <|
        (e.weightEquiv_symm_root i).symm ▸
          (p.isSimpleRoot_baseChange_iff S _).mpr (hb i hi)
  have hsupp {j : ι'} (hj : j ∈ (b.map e).support) : ∃ i ∈ b.support, e.indexEquiv i = j := by
    classical
    simpa [RootPairing.Base.support_map_eq] using hj
  obtain ⟨g, hg⟩ := exists_baseChangeMap_eq_hom D D' b hb hb' hf
  obtain ⟨g', hg'⟩ := exists_baseChangeMap_eq_hom (f := f.symm) D' D (e := e.symm) (b.map e)
    (fun j hj ↦ by obtain ⟨i, hi, rfl⟩ := hsupp hj; exact hb' i hi)
    (fun j hj ↦ by obtain ⟨i, hi, rfl⟩ := hsupp hj; simpa using hb i hi)
    (by rw [RootPairing.Equiv.weightEquiv_symm]; exact comapOfIso_symm_eq_reindex hf)
  let G : H ≅ L := ⟨g, g',
    CommHopfAlgCat.baseChangeMap_injective_hom hS (by simp [hg, hg']),
    CommHopfAlgCat.baseChangeMap_injective_hom hS (by simp [hg, hg'])⟩
  have hG : (CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso G = f :=
    Iso.ext (by simpa [G] using hg)
  exact ⟨G, hG, eq_of_baseChange_eq S (by rw [baseChange_comapOfIso, hG, baseChange_reindex, hf])⟩

end Descent

end ConnectedBase

section CharZero

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R]
  {H L : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] [Algebra.Smooth R L] {r : ℕ} {ι : Type v}
  {Y : Type w} [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
  {p : Pinning R H r} {q : Pinning R L r} (D : p.torus.RootGroups P) (D' : q.torus.RootGroups Q)
  {e : P.Equiv Q} {b : P.Base} {c : Q.Base}
  (hB : ∀ i, D.rootVector i ∈ p.borel.lieSubalgebra ↔ b.IsPos i)
  (hB' : ∀ j, D'.rootVector j ∈ q.borel.lieSubalgebra ↔ c.IsPos j) (hbc : b.map e = c)

include D D' hB hB' hbc

/-- **The isomorphism theorem over a Noetherian domain of characteristic zero.** Let `p` and `q` be
pinnings of groups over `R` whose tori have systems of root groups for `P` and `Q`. Let `b` and `c`
be the bases of `P` and `Q` whose positive roots are those of the Borel subgroups of `p` and `q`.
Then every isomorphism `e` from `P` to `Q` which sends `b` to `c` is induced by exactly one
isomorphism of the groups which transports `q` to `p` along `e`. -/
theorem existsUnique_comapOfIso_eq_reindex :
    ∃! f : H ≅ L, q.comapOfIso f = p.reindex e.weightEquiv.toAddEquiv := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  have := e.isReduced
  let M : (p.baseChange K).torus.RootModel (p.baseChange K).borel b :=
    ((D.baseChange K).rootModel
      (fun E _ _ _ ↦ (p.baseChange K).reductive.connectedSpace_baseChange E) fun i ↦
        (baseChange_rootVector_mem_iff D K i).trans (hB i)).copy
          (p.baseChange_torus K) (p.baseChange_borel K)
  let M' : (q.baseChange K).torus.RootModel (q.baseChange K).borel c :=
    ((D'.baseChange K).rootModel
      (fun E _ _ _ ↦ (q.baseChange K).reductive.connectedSpace_baseChange E) fun i ↦
        (baseChange_rootVector_mem_iff D' K i).trans (hB' i)).copy
          (q.baseChange_torus K) (q.baseChange_borel K)
  obtain ⟨f, hf, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex M' e hbc
  obtain ⟨g, -, hg⟩ := exists_mapIso_eq_of_baseChange_comapOfIso_eq_reindex D D' (e := e) b
    (fun i ↦ (D.isSimpleRoot_root_iff hB i).mpr)
    (hf.trans (congrArg _ (AddEquiv.ext fun x ↦ by simp [M, M'])))
  exact ⟨g, hg, fun g' hg' ↦ q.comapOfIso_injective (hg'.trans hg.symm)⟩

/-- **The isomorphism theorem in every characteristic.** Let `p` and `q` be pinnings of groups over
a Noetherian domain `R` of characteristic zero, for example `ℤ`, as in
`TauCeti.Pinning.existsUnique_comapOfIso_eq_reindex`. For every `R`-algebra `S` with connected
spectrum, an isomorphism of the based root data is induced by exactly one isomorphism of the groups
over `S` which transports the base change of `q` to that of `p`. The ring `S` need not be
Noetherian, and it can have any characteristic. -/
theorem existsUnique_baseChange_comapOfIso_eq_reindex (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] :
    ∃! f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L,
      (q.baseChange S).comapOfIso f = (p.baseChange S).reindex e.weightEquiv.toAddEquiv := by
  obtain ⟨g, hg, -⟩ := existsUnique_comapOfIso_eq_reindex D D' hB hB' hbc
  have hg' := (q.baseChange_comapOfIso S g).symm.trans (hg ▸ p.baseChange_reindex _ S)
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  exact ⟨_, hg', fun f hf ↦ q.baseChange_comapOfIso_injective_of_rootGroups D' c
    (fun j ↦ (D'.isSimpleRoot_root_iff hB' j).mpr) S (hf.trans hg'.symm)⟩

end CharZero

end TauCeti.Pinning

namespace TauCeti.SplitMaximalTorus.RootModel

section Aut

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base}

/-- If the torus of a pinning has a system of root groups, then every based automorphism of a based
root datum realized by the pinning acts on the characters as a based automorphism of the root datum
of the root groups. -/
private theorem exists_equiv_weightEquiv_eq {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H]
    {p : Pinning R H r} {T : SplitMaximalTorus R H r} (hT : p.torus = T)
    (D : T.RootGroups P)
    (hB : ∀ i, D.rootVector i ∈ p.borel.lieSubalgebra ↔ b.IsPos i)
    {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z] {Q : RootDatum κ X Z} {c : Q.Base}
    (M : p.torus.RootModel p.borel c) (δ : c.basedAut) :
    ∃ e : P.Equiv P, b.map e = b ∧ e.weightEquiv.toAddEquiv = (M.characterEquiv.symm.trans
      ((δ : Q.Aut).weightEquiv.trans M.characterEquiv)).toAddEquiv := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  let N : p.torus.RootModel p.borel b :=
    (D.rootModel (fun E _ _ _ ↦ p.reductive.connectedSpace_baseChange E) hB).copy hT rfl
  have hp : p.comapOfIso (Iso.refl H) = p.reindex (.refl _) := by
    rw [Pinning.comapOfIso_refl, Pinning.reindex_refl]
  obtain ⟨e, he, he'⟩ := M.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex N hp
  obtain ⟨e₁, he₁, he₁'⟩ := N.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex M hp
  refine ⟨RootPairing.Equiv.comp e (RootPairing.Equiv.comp (δ : Q.Aut) e₁), ?_, ?_⟩
  · rw [RootPairing.Base.map_comp, RootPairing.Base.map_comp, he₁,
      RootPairing.Base.map_eq_of_mem_basedAut δ.property, he]
  · rw [RootPairing.Equiv.weightEquiv_comp, RootPairing.Equiv.weightEquiv_comp, he', he₁']
    ext
    simp [N]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R]
  {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {p : Pinning R H r} (D : p.torus.RootGroups P)
  (hB : ∀ i, D.rootVector i ∈ p.borel.lieSubalgebra ↔ b.IsPos i)

include D hB

/-- **The pinned automorphisms are the automorphisms of the based root datum**, over a Noetherian
domain of characteristic zero: if the torus of the pinning `p` has a system of root groups, then the
action of the pinned automorphisms on any based root datum that `p` realizes is an isomorphism onto
the group of based automorphisms. -/
theorem pinnedAutHom_bijective_of_rootGroups {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {Q : RootDatum κ X Z} {c : Q.Base} (M : p.torus.RootModel p.borel c) :
    Function.Bijective M.pinnedAutHom := by
  refine ⟨M.pinnedAutHom_injective, fun δ ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := exists_equiv_weightEquiv_eq rfl D hB M δ
  exact M.exists_pinnedAutHom_eq_iff.mpr
    (he' ▸ (Pinning.existsUnique_comapOfIso_eq_reindex D D hB hB he).exists)

/-- **The pinned automorphisms are the automorphisms of the based root datum**, in every
characteristic: `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_bijective_of_rootGroups` after
base change from the domain `R` to any `R`-algebra `S` with connected spectrum. -/
theorem baseChange_pinnedAutHom_bijective_of_rootGroups (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {Q : RootDatum κ X Z} {c : Q.Base}
    (M : (p.baseChange S).torus.RootModel (p.baseChange S).borel c) :
    Function.Bijective M.pinnedAutHom := by
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  refine ⟨fun σ τ h ↦ ?_, fun δ ↦ ?_⟩
  · refine (p.baseChange S).characterAction_injective_of_comapOfIso_injective
      (p.baseChange_comapOfIso_injective_of_rootGroups D b
        (fun i ↦ (D.isSimpleRoot_root_iff hB i).mpr) S) ?_
    refine Multiplicative.toAdd.injective (AddEquiv.ext fun α ↦ ?_)
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective α
    rw [← characterEquiv_pinnedAutHom_smul, ← characterEquiv_pinnedAutHom_smul, h]
  · obtain ⟨e, he, he'⟩ := exists_equiv_weightEquiv_eq (p.baseChange_torus S) (D.baseChange S)
      (fun i ↦ by rw [p.baseChange_borel S, Pinning.baseChange_rootVector_mem_iff D S i, hB]) M δ
    exact M.exists_pinnedAutHom_eq_iff.mpr
      (he' ▸ (Pinning.existsUnique_baseChange_comapOfIso_eq_reindex D D hB hB he S).exists)

end Aut

end TauCeti.SplitMaximalTorus.RootModel
