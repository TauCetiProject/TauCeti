/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Base.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.RootGroups
import TauCeti.Algebra.AlgebraicGroup.Pinning.Rigidity
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Hom
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# The isomorphism theorem for pinned groups with root groups

Let `(G, T, B, (X_α))` and `(G', T', B', (X'_α))` be pinned reductive groups over a ring `R` with
connected spectrum. The isomorphism theorem says that every isomorphism of their based root data is
induced by exactly one isomorphism of the pinned groups. Over a field of characteristic zero this is
`TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`. This file proves
it over a Noetherian domain `R` of characteristic zero, such as `ℤ`, and over every `R`-algebra `S`
with connected spectrum, for the base changes of groups over `R`. So the residue characteristics of
`R` and the characteristic of `S` are arbitrary. There are two hypotheses. The tori `T` and `T'`
have systems of root groups `x_i : 𝔾ₐ → G` over `R` (`TauCeti.SplitMaximalTorus.RootGroups`), as in
the split groups of Chevalley. The root data of these systems have bases whose members are the
simple roots relative to the Borel subgroups `B` and `B'`, for instance because the positive roots
of the bases are those of the Borel subgroups. It is not proved here that every split group has such
data.

The proof has two steps.

* Let `R → S` be injective, with `R` Noetherian and both spectra connected. Then an isomorphism
  `G_S ≅ G'_S` of pinned groups is the base change of an isomorphism `G ≅ G'`. It is given over `R`
  on the maximal torus. On the root group of a simple root `α` it is `x_α(t) ↦ x'_α(c t)`, where the
  scalar `c` is a unit of `R`, since `X_α` and the root vector of `x_α` are both bases of the root
  space of `α` over `R`. By
  `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_map_eq_of_rootVector` it is given over `R` on
  the whole group.
* This applies to the fraction field `S` of a domain `R` of characteristic zero, where the
  isomorphism exists. The isomorphism of groups which it gives over `R` can be extended to every
  `R`-algebra `S`. If the spectrum of `S` is connected, then the base changes of the pinnings are
  defined, the extended isomorphism matches them, and it is the only one which does so by
  `TauCeti.Pinning.baseChange_comapOfIso_injective_of_rootGroups`.

As a consequence, under the same hypotheses on the root groups and the base, the pinned
automorphisms of `G_S` are the automorphisms of its based root datum if the spectrum of `S` is
connected.

An isomorphism of groups is written contravariantly, as an isomorphism `f : H ≅ L` of coordinate
Hopf algebras. That it transports one pinning to the other along an isomorphism `φ` of the character
lattices is written `q.comapOfIso f = p.reindex φ`.

## Main results

* `TauCeti.Pinning.exists_mapIso_eq_of_baseChange_comapOfIso_eq_reindex`: isomorphisms of pinned
  groups descend along injective maps from a Noetherian ring.
* `TauCeti.Pinning.existsUnique_comapOfIso_eq_reindex_of_rootGroups`: **the isomorphism theorem**
  over a Noetherian domain of characteristic zero.
* `TauCeti.Pinning.existsUnique_baseChange_comapOfIso_eq_reindex_of_rootGroups`: the isomorphism
  theorem over every algebra with connected spectrum over such a domain.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_bijective_of_rootGroups` and
  `TauCeti.SplitMaximalTorus.RootModel.baseChange_pinnedAutHom_bijective_of_rootGroups`: the group
  of pinned automorphisms is the group of automorphisms of the based root datum, under the same
  hypotheses.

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

section ConnectedBase

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H L : CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] [Algebra.Smooth R L]
  {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'}
  [AddCommGroup Y'] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'} {p : Pinning R H r} {q : Pinning R L r}
  (D : p.torus.RootGroups P) (D' : q.torus.RootGroups Q)

omit [Algebra.Smooth R L] in
/-- If the torus `T` of a pinning has a system of root groups for `P`, then the pinning realizes `P`
with the base of its simple roots. The two equal tori `p.torus` and `T` allow for base changes. -/
private theorem exists_rootModel {T : SplitMaximalTorus R H r} (hT : p.torus = T)
    (D : T.RootGroups P) {b : P.Base}
    (hb : ∀ i, p.torus.IsSimpleRoot p.borel (P.root i) ↔ i ∈ b.support) :
    ∃ M : p.torus.RootModel p.borel b, M.characterEquiv = .refl ℤ _ := by
  subst hT
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  exact ⟨D.rootModel ⟨x.asIdeal.ResidueField, inferInstance, inferInstance,
    p.reductive.connectedSpace_baseChange _⟩ hb, D.rootModel_characterEquiv _ hb⟩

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
  obtain ⟨c, hc⟩ := D.exists_unit_baseChange_rootVector hi
  obtain ⟨c', hc'⟩ := D'.exists_unit_baseChange_rootVector hi'
  refine ⟨c'⁻¹ * c, fun S _ _ _ f hf ↦ ?_⟩
  have h := dualCotangentMap_rootVector_of_comapOfIso_eq_reindex hf
    ⟨_, (q.isSimpleRoot_baseChange_iff S _).mpr hi'⟩
  have hp : (p.baseChange S).rootVector ⟨_, (isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex hf
      _).mpr ((q.isSimpleRoot_baseChange_iff S _).mpr hi')⟩ =
        (p.baseChange S).rootVector ⟨P.root i, (p.isSimpleRoot_baseChange_iff S _).mpr hi⟩ :=
    congrArg _ (Subtype.ext (e.weightEquiv_symm_root i))
  rw [hp, hc, hc', map_smul] at h
  refine (c'.isUnit.map (algebraMap R S)).smul_left_cancel.mp (h.trans ?_)
  rw [smul_smul, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]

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
  exact ⟨G, hG, baseChange_injective S (by rw [baseChange_comapOfIso, hG, baseChange_reindex, hf])⟩

end Descent

end ConnectedBase

section CharZero

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R]
  {H L : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] [Algebra.Smooth R L] {r : ℕ} {ι : Type v}
  {Y : Type w} [AddCommGroup Y] {ι' : Type v'} {Y' : Type w'} [AddCommGroup Y']
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
  {p : Pinning R H r} {q : Pinning R L r} (D : p.torus.RootGroups P) (D' : q.torus.RootGroups Q)
  {e : P.Equiv Q} {b : P.Base} {c : Q.Base}
  (hb : ∀ i, p.torus.IsSimpleRoot p.borel (P.root i) ↔ i ∈ b.support)
  (hc : ∀ j, q.torus.IsSimpleRoot q.borel (Q.root j) ↔ j ∈ c.support) (hbc : b.map e = c)

include D D' hb hc hbc

/-- **The isomorphism theorem over a Noetherian domain of characteristic zero.** Let `p` and `q` be
pinnings of groups over `R` whose tori have systems of root groups for `P` and `Q`. Let `b` and `c`
be bases of `P` and `Q` whose members are the simple roots of `p` and `q`. Then every isomorphism
`e` from `P` to `Q` which sends `b` to `c` is induced by exactly one isomorphism of the groups which
transports `q` to `p` along `e`.

If the positive roots of `p` are those of the base `b`, then `hb` holds by
`TauCeti.SplitMaximalTorus.RootGroups.isSimpleRoot_root_iff`. -/
theorem existsUnique_comapOfIso_eq_reindex_of_rootGroups :
    ∃! f : H ≅ L, q.comapOfIso f = p.reindex e.weightEquiv.toAddEquiv := by
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  obtain ⟨M, hM⟩ := exists_rootModel (p.baseChange_torus K) (D.baseChange K)
    fun i ↦ (p.isSimpleRoot_baseChange_iff K _).trans (hb i)
  obtain ⟨M', hM'⟩ := exists_rootModel (q.baseChange_torus K) (D'.baseChange K)
    fun j ↦ (q.isSimpleRoot_baseChange_iff K _).trans (hc j)
  obtain ⟨f, hf, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex M' e hbc
  obtain ⟨g, -, hg⟩ := exists_mapIso_eq_of_baseChange_comapOfIso_eq_reindex D D' (e := e) b
    (fun i ↦ (hb i).mpr) (hf.trans (congrArg _ (AddEquiv.ext fun x ↦ by simp [hM, hM'])))
  exact ⟨g, hg, fun g' hg' ↦ q.comapOfIso_injective (hg'.trans hg.symm)⟩

/-- **The isomorphism theorem in every characteristic.** Let `p` and `q` be pinnings of groups over
a Noetherian domain `R` of characteristic zero, for example `ℤ`, as in
`TauCeti.Pinning.existsUnique_comapOfIso_eq_reindex_of_rootGroups`. For every `R`-algebra `S` with
connected spectrum, an isomorphism of the based root data is induced by exactly one isomorphism of
the groups over `S` which transports the base change of `q` to that of `p`. The ring `S` need not be
Noetherian, and it can have any characteristic. -/
theorem existsUnique_baseChange_comapOfIso_eq_reindex_of_rootGroups (S : Type u) [CommRing S]
    [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] :
    ∃! f : CommHopfAlgCat.baseChange (K := S) H ≅ CommHopfAlgCat.baseChange (K := S) L,
      (q.baseChange S).comapOfIso f = (p.baseChange S).reindex e.weightEquiv.toAddEquiv := by
  obtain ⟨g, hg, -⟩ := existsUnique_comapOfIso_eq_reindex_of_rootGroups D D' hb hc hbc
  have hg' := (q.baseChange_comapOfIso S g).symm.trans (hg ▸ p.baseChange_reindex _ S)
  exact ⟨_, hg', fun f hf ↦ q.baseChange_comapOfIso_injective_of_rootGroups D' c
    (fun j ↦ (hc j).mpr) S (hf.trans hg'.symm)⟩

end CharZero

end TauCeti.Pinning

namespace TauCeti.SplitMaximalTorus.RootModel

section Aut

variable {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {b : P.Base}

/-- If the torus of a pinning has a system of root groups for `P`, and `b` is a base of `P` whose
members are the simple roots of the pinning, then every based automorphism of a based root datum
realized by the pinning acts on the characters as an automorphism of `P` which preserves `b`. -/
private theorem exists_equiv_weightEquiv_eq {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H]
    {p : Pinning R H r} {T : SplitMaximalTorus R H r} (hT : p.torus = T) (D : T.RootGroups P)
    (hb : ∀ i, p.torus.IsSimpleRoot p.borel (P.root i) ↔ i ∈ b.support)
    {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z] {Q : RootDatum κ X Z} {c : Q.Base}
    (M : p.torus.RootModel p.borel c) (δ : c.basedAut) :
    ∃ e : P.Equiv P, b.map e = b ∧ e.weightEquiv.toAddEquiv = (M.characterEquiv.symm.trans
      ((δ : Q.Aut).weightEquiv.trans M.characterEquiv)).toAddEquiv := by
  obtain ⟨N, hN⟩ := Pinning.exists_rootModel hT D hb
  obtain ⟨e, he, he'⟩ := M.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex N
    (p.comapOfIso_refl.trans p.reindex_refl.symm)
  refine ⟨e.autCongr (δ : Q.Aut), RootPairing.Base.map_eq_of_mem_basedAut <|
    he ▸ (RootPairing.Base.autCongr_mem_basedAut_map_iff e).mpr δ.property, AddEquiv.ext fun x ↦ ?_⟩
  refine (RootPairing.Equiv.weightEquiv_autCongr_apply e _ x).trans ?_
  simp [he', hN]

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R]
  {H : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {p : Pinning R H r} (D : p.torus.RootGroups P)
  (hb : ∀ i, p.torus.IsSimpleRoot p.borel (P.root i) ↔ i ∈ b.support)

include D hb

/-- **The pinned automorphisms are the automorphisms of the based root datum**, over a Noetherian
domain of characteristic zero: if the torus of the pinning `p` has a system of root groups for `P`,
and `P` has a base whose members are the simple roots of `p`, then the action of the pinned
automorphisms on any based root datum that `p` realizes is an isomorphism onto the group of based
automorphisms. -/
theorem pinnedAutHom_bijective_of_rootGroups {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {Q : RootDatum κ X Z} {c : Q.Base} (M : p.torus.RootModel p.borel c) :
    Function.Bijective M.pinnedAutHom := by
  refine ⟨M.pinnedAutHom_injective, fun δ ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := exists_equiv_weightEquiv_eq rfl D hb M δ
  exact M.exists_pinnedAutHom_eq_iff.mpr
    (he' ▸ (Pinning.existsUnique_comapOfIso_eq_reindex_of_rootGroups D D hb hb he).exists)

/-- **The pinned automorphisms are the automorphisms of the based root datum**, in every
characteristic: `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_bijective_of_rootGroups` after
base change from the domain `R` to any `R`-algebra `S` with connected spectrum. The root groups and
the base whose members are the simple roots of `p` are given over `R`. -/
theorem baseChange_pinnedAutHom_bijective_of_rootGroups (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] {κ X Z : Type*} [AddCommGroup X] [AddCommGroup Z]
    {Q : RootDatum κ X Z} {c : Q.Base}
    (M : (p.baseChange S).torus.RootModel (p.baseChange S).borel c) :
    Function.Bijective M.pinnedAutHom := by
  refine ⟨M.pinnedAutHom_injective_of_characterAction_injective <|
    (p.baseChange S).characterAction_injective_of_comapOfIso_injective <|
      p.baseChange_comapOfIso_injective_of_rootGroups D b (fun i ↦ (hb i).mpr) S, fun δ ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := exists_equiv_weightEquiv_eq (p.baseChange_torus S) (D.baseChange S)
    (fun i ↦ (p.isSimpleRoot_baseChange_iff S _).trans (hb i)) M δ
  exact M.exists_pinnedAutHom_eq_iff.mpr
    (he' ▸ (Pinning.existsUnique_baseChange_comapOfIso_eq_reindex_of_rootGroups D D hb hb
      he S).exists)

end Aut

end TauCeti.SplitMaximalTorus.RootModel
