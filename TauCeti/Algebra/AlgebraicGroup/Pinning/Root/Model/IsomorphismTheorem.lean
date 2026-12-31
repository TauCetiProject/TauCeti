/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.Lie.Reductive.Pinning
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length

/-!
# The isomorphism theorem for pinned reductive groups

Let `G` and `G'` be split reductive groups over a field of characteristic zero with pinnings `p` and
`q`, and let their based root data `(P, b)` and `(Q, c)` be realized on the tori of the pinnings by
root models (`TauCeti.SplitMaximalTorus.RootModel`). This file proves that every isomorphism
`(P, b) ≃ (Q, c)` is induced by exactly one isomorphism of the groups which matches the pinnings.
Conversely, over any base ring with connected spectrum, an isomorphism matching the pinnings induces
an isomorphism of the based root data, and one matching only the tori induces an isomorphism of the
root data. For `G = G'` this gives a homomorphism from the group of automorphisms which preserve the
torus to the group of automorphisms of the root datum, and one from the group of
pinned automorphisms to the group of automorphisms of the based root datum. The second is injective
over a domain of characteristic zero, and an isomorphism over a field of characteristic zero.

As in `TauCeti.Pinning.comapOfIso`, an isomorphism is written on coordinate Hopf algebras, and it
matches the pinnings if it transports `q` to a reindexing of `p` by an isomorphism of the character
lattices.

## Outline of the proof

The Lie algebras of `G` and `G'` are pinned along the realization of the common based root datum
(`TauCeti.SplitMaximalTorus.RootModel.exists_isPinning`), so there is an isomorphism between them
which matches the tori and the simple root vectors. On the tori it is the differential of the
isomorphism given by the characters, so it integrates to an isomorphism of the groups
(`TauCeti.SplitMaximalTorus.existsUnique_iso_derivationCompLieHom_eq`). This matches the Borel
subgroups, since a Borel subgroup containing the torus is determined by its simple roots.

For the converse, the action on characters matches the roots, and it matches the coroots because it
matches the Weyl groups of the tori.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.stabilizerAutHom`: the homomorphism from the automorphisms
  which preserve the split maximal torus to the automorphisms of the root datum, over any base ring
  with connected spectrum if the cotangent space of the group at the identity is projective. Its
  kernel consists of the automorphisms which are the identity on the
  torus (`TauCeti.SplitMaximalTorus.RootModel.ker_stabilizerAutHom`).
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom`: the homomorphism from the pinned
  automorphisms to the based automorphisms of the root datum, over any base ring with connected
  spectrum.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutEquiv`: over a field of characteristic zero it is
  an isomorphism.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_pinning_comapOfIso_eq_reindex`: the isomorphism
  theorem, over a field of characteristic zero.
* `TauCeti.SplitMaximalTorus.RootModel.exists_equiv_of_comapOfIso_eq_reindex`: an isomorphism of
  groups which matches split maximal tori induces an isomorphism of root data. It is one of based
  root data if the isomorphism also matches the subgroups which determine the bases
  (`TauCeti.SplitMaximalTorus.RootModel.exists_equiv_map_eq_of_comapOfIso_eq_reindex`).
* `TauCeti.SplitMaximalTorus.RootModel.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex`: an
  isomorphism of pinned groups induces an isomorphism of based root data.
* `TauCeti.SplitMaximalTorus.RootModel.exists_stabilizerAutHom_innerAut_eq`: every
  element of the Weyl group comes from an inner automorphism of the group.
* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom_injective`: over a domain of characteristic zero
  a pinned automorphism is determined by its based automorphism.
* `TauCeti.SplitMaximalTorus.RootModel.dualCotangentMap_simpleRootVector`: a pinned automorphism
  permutes the simple root vectors through its based automorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25 and Remark 23.26.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
-/

public section

open CategoryTheory Module

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section CharZero

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H L : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  [Algebra.FiniteType k L] [Algebra.Smooth k L] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {q : Pinning k L r}
  (M : p.torus.RootModel p.borel b) (N : q.torus.RootModel q.borel b)

/-- The Lie algebras of two pinned groups with the same based root datum are isomorphic. -/
private theorem exists_lieEquiv :
    ∃ θ : Dual k (Bialgebra.CotangentSpace k L) ≃ₗ⁅k⁆ Dual k (Bialgebra.CotangentSpace k H),
      (∀ v, θ (N.torusVector v) = M.torusVector v) ∧
        ∀ i, θ (N.simpleRootVector i) = M.simpleRootVector i := by
  obtain ⟨F, hF⟩ := M.exists_isPinning
  obtain ⟨F', hF'⟩ := N.exists_isPinning
  obtain ⟨θ, ⟨h, h'⟩, -⟩ := hF'.existsUnique_lieEquiv_of_finiteDimensional hF (by simp) (.refl _)
  exact ⟨θ, by simpa using h, by simpa using h'⟩

omit [CharZero k] in
/-- Restricting to the torus of `M` through the identification of characters turns the torus vectors
of `N` into those of `M`. -/
private theorem tangentVector_comp_characterCoordinateRingIso {T : SplitMaximalTorus k H r}
    {B : HopfIdeal k H} {T' : SplitMaximalTorus k L r} {B' : HopfIdeal k L} (M : T.RootModel B b)
    (N : T'.RootModel B' b) (v : X →ₗ[ℤ] k) :
    BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)
        (T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom).hom
        (v ∘ₗ N.characterEquiv.symm.toLinearMap) = M.torusVector v := by
  let φ := (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv
  have hφ : (AddEquiv.toMultiplicative φ).toMonoidHom =
      AddMonoidHom.toMultiplicative φ.toAddMonoidHom := by
    ext
    simp
  have hv : (v ∘ₗ N.characterEquiv.symm.toLinearMap) ∘ₗ φ.toAddMonoidHom.toIntLinearMap =
      v ∘ₗ M.characterEquiv.symm.toLinearMap := by
    ext
    simp [φ]
  rw [CommHopfAlgCat.hom_comp, SplitTorus.hom_characterCoordinateRingIso_hom,
    MonoidAlgebra.domCongrBialgEquiv_toBialgHom, hφ, torusVector_apply, ← hv]
  exact BialgHom.tangentVector_mapDomainBialgHom_comp (X := ULift.{u} (Fin r) →₀ ℤ)
    T.coordinateMap.hom φ.toAddMonoidHom _

omit [CharZero k] in
/-- A homomorphism of Lie algebras which matches the torus vectors of two root models restricts to
the Lie algebras of the tori as the differential of the identification of characters. -/
private theorem comp_derivationCompLieHom_coordinateMap {T : SplitMaximalTorus k H r}
    {B : HopfIdeal k H} {T' : SplitMaximalTorus k L r} {B' : HopfIdeal k L} (M : T.RootModel B b)
    (N : T'.RootModel B' b) {θ : Derivation k L (Bialgebra.CounitAlgebra k L k) →ₗ⁅k⁆
      Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hθ : ∀ v, θ (Derivation.cotangentLinearEquiv (B := k) (N.torusVector v)) =
      Derivation.cotangentLinearEquiv (B := k) (M.torusVector v)) :
    θ.comp (derivationCompLieHom (B := k) T'.coordinateMap.hom) =
      derivationCompLieHom (B := k) (T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k
        (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom).hom := by
  refine LieHom.ext fun d ↦ ?_
  obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv k
    (ULift.{u} (Fin r) →₀ ℤ) k).symm.surjective d
  obtain ⟨v, rfl⟩ : ∃ v : X →ₗ[ℤ] k, v ∘ₗ N.characterEquiv.symm.toLinearMap = c :=
    ⟨c ∘ₗ N.characterEquiv.toLinearMap, by ext; simp⟩
  have h := hθ v
  rw [← tangentVector_comp_characterCoordinateRingIso M N v, torusVector_apply,
    BialgHom.cotangentLinearEquiv_tangentVector,
    BialgHom.cotangentLinearEquiv_tangentVector] at h
  rwa [LieHom.comp_apply, derivationCompLieHom_apply, derivationCompLieHom_apply]

/-- The isomorphism with prescribed differential and prescribed restriction to the torus. -/
private theorem exists_iso :
    ∃ e : H ≅ L, e.hom ≫ q.torus.coordinateMap = p.torus.coordinateMap ≫
        (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom ∧
      ∀ i, Derivation.dualCotangentMap e.hom.hom (N.simpleRootVector i) =
        M.simpleRootVector i := by
  obtain ⟨θ, hθ, hθ'⟩ := M.exists_lieEquiv N
  have hθd (x) : ((Derivation.cotangentDualLieEquiv.symm.trans θ).trans
      Derivation.cotangentDualLieEquiv).toLieHom (Derivation.cotangentLinearEquiv (B := k) x) =
        Derivation.cotangentLinearEquiv (B := k) (θ x) := by
    simp
  obtain ⟨e, ⟨he, he'⟩, -⟩ := q.torus.existsUnique_iso_derivationCompLieHom_eq
    q.reductive.reductiveCommHopfAlgProperty
    p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected
    ((Derivation.cotangentDualLieEquiv.symm.trans θ).trans Derivation.cotangentDualLieEquiv)
    (p.torus.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom)
    (CommHopfAlgCat.comp_iso_hom_surjective p.torus.surjective _)
    (comp_derivationCompLieHom_coordinateMap M N fun v ↦ by rw [hθd, hθ])
  refine ⟨e, he', fun i ↦ ?_⟩
  apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap]
  have := LieHom.congr_fun he (Derivation.cotangentLinearEquiv (B := k) (N.simpleRootVector i))
  rw [derivationCompLieHom_apply] at this
  rw [this, hθd, hθ']

/-- The existence part of the isomorphism theorem, for two models of the same based root datum. -/
private theorem exists_pinning_comapOfIso_eq_reindex :
    ∃ e : H ≅ L, q.comapOfIso e =
      p.reindex (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv := by
  obtain ⟨e, he, he'⟩ := M.exists_iso N
  have htorus : (q.comapOfIso e).torus =
      (p.reindex (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).torus :=
    SplitMaximalTorus.ext <| by
      rw [Pinning.comapOfIso_torus, comapOfIso_coordinateMap, he, Pinning.reindex_torus,
        reindex_coordinateMap]
  have hsimple (α) : q.torus.IsSimpleRoot q.borel α ↔ p.torus.IsSimpleRoot p.borel
      ((M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv.symm α) := by
    rw [M.isSimpleRoot_iff, N.isSimpleRoot_iff]
    simp [← LinearEquiv.symm_apply_eq]
  refine ⟨e, Pinning.ext_rootVector htorus ?_ fun α h h' ↦ ?_⟩
  · refine borel_eq_of_isSimpleRoot_imp p.reductive
      (q.comapOfIso e).torus (q.comapOfIso e).isBorel (q.comapOfIso e).borel_le_torus
      (Pinning.isBorel _) (htorus ▸ Pinning.borel_le_torus _) fun α ↦ ?_
    rw [q.isSimpleRoot_comapOfIso_iff, htorus, hsimple, ← p.isSimpleRoot_reindex_iff]
    exact fun h ↦ h.isPositiveRoot
  · obtain ⟨i, hi, rfl⟩ := (N.isSimpleRoot_iff α).mp ((q.isSimpleRoot_comapOfIso_iff e α).mp h)
    rw [Pinning.comapOfIso_rootVector, Pinning.reindex_rootVector]
    have := he' ⟨i, hi⟩
    rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector] at this
    exact this.trans (congrArg p.rootVector (Subtype.ext (by simp)))

/-- **The isomorphism theorem for pinned reductive groups.** Let `G` and `G'` be split reductive
groups over a field of characteristic zero with pinnings `p` and `q`, whose based root data are
`(P, b)` and `(Q, c)`. For every isomorphism `e` of based root data there is exactly one isomorphism
`f : G' ≅ G`, given here on coordinate Hopf algebras, which matches the pinnings and acts on the
characters of the tori through `e`. -/
theorem existsUnique_pinning_comapOfIso_eq_reindex {ι' X' Y' : Type*} [AddCommGroup X']
    [AddCommGroup Y'] {Q : RootDatum ι' X' Y'} {c : Q.Base} (M : p.torus.RootModel p.borel b)
    (N : q.torus.RootModel q.borel c) (e : P.Equiv Q) (h : b.map e = c) :
    ∃! f : H ≅ L, q.comapOfIso f = p.reindex (M.characterCongr N e) := by
  obtain ⟨f, hf⟩ := (M.map e h).exists_pinning_comapOfIso_eq_reindex N
  have he : ((M.map e h).characterEquiv.symm.trans N.characterEquiv).toAddEquiv =
      M.characterCongr N e := (M.eq_characterCongr_iff N).mpr fun x ↦ by simp
  rw [he] at hf
  exact ⟨f, hf, fun f' hf' ↦ q.comapOfIso_injective (hf'.trans hf.symm)⟩

end CharZero

section Converse

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H L : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.FiniteType R L] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}

section Torus

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R L)]
  {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} {T' : SplitMaximalTorus R L r}
  {B' : HopfIdeal R L}

omit [Module.Projective R (Bialgebra.CotangentSpace R L)] in
/-- The action on characters of an isomorphism matching two tori conjugates a root reflection for
the first torus to an element of the Weyl group of the second. -/
private theorem congr_reflection_mem_weylGroup (M : T.RootModel B b) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : T'.comapOfIso f = T.reindex φ) (i : ι) :
    ((AddEquiv.toMultiplicative φ).symm.trans (AddEquiv.toMultiplicative
        (M.characterEquiv.symm.trans
          ((P.reflection i).trans M.characterEquiv)).toAddEquiv)).trans
            (AddEquiv.toMultiplicative φ) ∈
      BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T'.coordinateMap.hom
        T'.surjective := by
  refine (BialgHom.symm_trans_trans_mem_weylGroup_iff_of_comp_eq (f := CommHopfAlgCat.ofIso f)
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.surjective T'.surjective ?_).mpr ?_
  · rw [← hom_comapOfIso_coordinateMap, h, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
      SplitTorus.hom_characterCoordinateRingIso_hom]
  · have hx (x : X) : AddEquiv.toMultiplicative (M.characterEquiv.symm.trans
        ((P.reflection i).trans M.characterEquiv)).toAddEquiv (.ofAdd (M.characterEquiv x)) =
          .ofAdd (M.characterEquiv (P.reflection i x)) := by simp
    obtain ⟨g, hg⟩ := M.exists_normalizerCharacterHom_apply_eq_reflection i
    refine (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mpr
      ⟨g, MulEquiv.ext fun χ ↦ ?_⟩
    obtain ⟨α, rfl⟩ := Multiplicative.ofAdd.surjective χ
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective α
    exact (hg x).trans (hx x).symm

/-- The action on characters of an isomorphism matching two tori carries the roots to the roots. -/
private theorem image_range_root_eq (M : T.RootModel B b) (N : T'.RootModel B' c) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : T'.comapOfIso f = T.reindex φ) :
    M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm) ''
      Set.range P.root = Set.range Q.root := by
  ext x
  obtain ⟨x, rfl⟩ :=
    (M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm)).surjective x
  have hroot := T.mem_nontrivialAdjointWeights_reindex_iff φ (φ (M.characterEquiv x))
  rw [← h, hom_comapOfIso_coordinateMap, Derivation.nontrivialAdjointWeights_comp_bialgEquiv,
    φ.symm_apply_apply, M.mem_nontrivialAdjointWeights_iff, N.mem_nontrivialAdjointWeights_iff]
    at hroot
  rw [(LinearEquiv.injective _).mem_set_image]
  simpa [LinearEquiv.eq_symm_apply] using hroot.symm

/-- **An isomorphism of groups with split maximal tori induces an isomorphism of root data**, over
any base ring with connected spectrum, if the cotangent spaces of the groups at the identity are
projective. If `f` matches the tori and acts on their characters by `φ`, then `φ` comes from an
equivalence of root data. The root models determine bases by means of the subgroups `B` and `B'`,
but `f` need not match these subgroups. -/
theorem exists_equiv_of_comapOfIso_eq_reindex (M : T.RootModel B b) (N : T'.RootModel B' c)
    {f : H ≅ L} {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : T'.comapOfIso f = T.reindex φ) :
    ∃ e : P.Equiv Q,
      e.weightEquiv = M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm) := by
  let W := BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    T'.coordinateMap.hom T'.surjective
  have := N.finite_index
  have := N.isReduced
  have := Q.finite_weylGroup_of_base c
  have : Finite W := .of_equiv _ N.weylGroupEquiv.symm.toEquiv
  -- The automorphisms of the weight lattice of `Q`, as automorphisms of the characters.
  let ψ : (X' ≃ₗ[ℤ] X') ≃* MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    (mulAutMultiplicativeEquivIntLinearEquiv X').symm.trans
      (MulAut.congr (AddEquiv.toMultiplicative N.characterEquiv.toAddEquiv))
  exact RootPairing.exists_weightEquiv_eq_of_conj_mem P Q (φ := ψ.toMonoidHom) ψ.injective W
    (g := M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm))
    (fun i ↦ by
      convert M.congr_reflection_mem_weylGroup h i
      ext
      simp [ψ])
    (fun j ↦ by
      convert N.congr_reflection_mem_weylGroup (f := .refl _) (φ := .refl _)
        (by rw [comapOfIso_refl, reindex_refl]) j
      ext
      simp [ψ])
    (M.image_range_root_eq N h)

/-- **An isomorphism of groups which matches split maximal tori and the subgroups `B` and `B'`
induces an isomorphism of based root data**, over any base ring with connected spectrum, if the
cotangent spaces of the groups at the identity are projective. If `f` acts on the characters of the
tori by `φ`, then `φ` comes from an equivalence of root data which carries the base to the base.
Apart from the two root models, the only condition on `B` and `B'` is that `f` matches them, and no
condition on root vectors is needed. -/
theorem exists_equiv_map_eq_of_comapOfIso_eq_reindex (M : T.RootModel B b)
    (N : T'.RootModel B' c) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : T'.comapOfIso f = T.reindex φ)
    (hB : B'.comapOfSurjective f.hom.hom (ConcreteCategory.bijective_of_isIso f.hom).2 = B) :
    ∃ e : P.Equiv Q, b.map e = c ∧
      e.weightEquiv = M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm) := by
  obtain ⟨e, he⟩ := M.exists_equiv_of_comapOfIso_eq_reindex N h
  refine ⟨e, ?_, he⟩
  have hsimple (α : ULift.{u} (Fin r) →₀ ℤ) :
      T'.IsSimpleRoot B' (φ α) ↔ T.IsSimpleRoot B α := by
    rw [← T'.isSimpleRoot_comapOfIso_iff B' f, h, hB, isSimpleRoot_reindex_iff, φ.symm_apply_apply]
  have hroot (i : ι) :
      N.characterEquiv (Q.root (e.indexEquiv i)) = φ (M.characterEquiv (P.root i)) := by
    rw [(LinearEquiv.symm_apply_eq _).mp (e.weightEquiv_symm_root i), he]
    simp
  have hsupport (i : ι) : e.indexEquiv i ∈ c.support ↔ i ∈ b.support := by
    rw [← N.isSimpleRoot_root_iff, hroot, hsimple, M.isSimpleRoot_root_iff]
  classical
  ext j
  obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
  simp [hsupport]

end Torus

/-- **An isomorphism of pinned groups induces an isomorphism of based root data**, over any base
ring with connected spectrum. If `f` matches the pinnings and acts on the characters of the tori by
`φ`, then `φ` comes from an equivalence of root data which carries the base to the base. -/
theorem exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex [Algebra.Smooth R H]
    [Algebra.Smooth R L] {p : Pinning R H r} {q : Pinning R L r} (M : p.torus.RootModel p.borel b)
    (N : q.torus.RootModel q.borel c) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : q.comapOfIso f = p.reindex φ) :
    ∃ e : P.Equiv Q, b.map e = c ∧
      e.weightEquiv = M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm) :=
  M.exists_equiv_map_eq_of_comapOfIso_eq_reindex N
    (by rw [← Pinning.comapOfIso_torus, h, Pinning.reindex_torus])
    (by rw [← Pinning.comapOfIso_borel, h, Pinning.reindex_borel])

end Converse

section StabilizerAutHom

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u} [CommRing R]
  [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}
  {T : SplitMaximalTorus R H r} {B : HopfIdeal R H} (M : T.RootModel B b)

/-- The action on the characters of an automorphism which preserves the torus is an automorphism of
the root datum. -/
private theorem exists_aut (σ : T.stabilizerAut) :
    ∃ e : P.Aut, ∀ x, M.characterEquiv (e • x) =
      (T.characterAction σ).toAdd (M.characterEquiv x) := by
  obtain ⟨e, he⟩ :=
    M.exists_equiv_of_comapOfIso_eq_reindex M (T.comapOfIso_eq_reindex_characterAction σ)
  refine ⟨e, fun x ↦ ?_⟩
  rw [← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply, he]
  simp

/-- **The automorphism of the root datum induced by an automorphism of the group which preserves the
split maximal torus**, over any base ring with connected spectrum, if the cotangent space of the
group at the identity is projective. It is the automorphism with the same action on the weight
lattice
(`TauCeti.SplitMaximalTorus.RootModel.characterEquiv_stabilizerAutHom_smul`). -/
noncomputable def stabilizerAutHom : T.stabilizerAut →* P.Aut :=
  .mk' (fun σ ↦ (M.exists_aut σ).choose) fun σ τ ↦ by
    refine eq_of_smul_eq_smul fun x : X ↦ M.characterEquiv.injective ?_
    rw [(M.exists_aut _).choose_spec, mul_smul, (M.exists_aut σ).choose_spec,
      (M.exists_aut τ).choose_spec, map_mul]
    simp

/-- The automorphism of the root datum induced by `σ` acts on the weight lattice as `σ` acts on the
characters of the torus. -/
@[simp]
theorem characterEquiv_stabilizerAutHom_smul (σ : T.stabilizerAut) (x : X) :
    M.characterEquiv (M.stabilizerAutHom σ • x) =
      (T.characterAction σ).toAdd (M.characterEquiv x) :=
  (M.exists_aut σ).choose_spec x

/-- The automorphism of the root datum induced by `σ` is characterized by the reparametrization of
the torus to which `σ` transports it. -/
theorem stabilizerAutHom_eq_iff {σ : T.stabilizerAut} {e : P.Aut} :
    M.stabilizerAutHom σ = e ↔
      T.comapOfIso (σ : Aut H).asIso = T.reindex (M.characterCongr M e) := by
  simp only [← toAdd_characterAction_eq_iff, eq_characterCongr_iff,
    ← characterEquiv_stabilizerAutHom_smul, M.characterEquiv.injective.eq_iff,
    ← RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightHom_apply_eq_smul]
  exact ⟨fun h x ↦ by rw [h], eq_of_smul_eq_smul⟩

/-- **The kernel of the action on the root datum** consists of the automorphisms which are the
identity on the torus. -/
theorem ker_stabilizerAutHom : M.stabilizerAutHom.ker = T.fixingAut.subgroupOf T.stabilizerAut := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_fixingAut_iff, stabilizerAutHom_eq_iff,
    RootPairing.Equiv.one_eq_id, characterCongr_id, reindex_refl]

/-- **Every element of the Weyl group comes from an inner automorphism of the group** which
preserves the split maximal torus, over any base ring with connected spectrum, if the cotangent
space of the group at the identity is projective. -/
theorem exists_stabilizerAutHom_innerAut_eq (w : P.weylGroup) :
    ∃ g : BialgHom.normalizerPoints (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
        T.coordinateMap.hom T.surjective,
      M.stabilizerAutHom ⟨H.innerAut g, T.innerAut_mem_stabilizerAut_iff.mpr g.property⟩ = w := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mp
    (M.weylGroupEquiv.symm w).property
  refine ⟨g, M.stabilizerAutHom_eq_iff.mpr ?_⟩
  rw [Subgroup.coe_mk, CommHopfAlgCat.innerAut_asIso]
  refine (T.comapOfIso_innerConjugationIso_inv_eq_reindex g).trans (congrArg T.reindex ?_)
  refine (M.eq_characterCongr_iff M).mpr fun x ↦ ?_
  have hw := M.weylGroupEquiv_apply (M.weylGroupEquiv.symm w) x
  rw [MulEquiv.apply_symm_apply, Subgroup.smul_def, ← RootPairing.Equiv.weightHom_apply_eq_smul,
    RootPairing.Equiv.weightHom_apply] at hw
  rw [hg, AddEquiv.toMultiplicative_symm_apply_apply]
  -- The goal and `hw` differ only in how they write the type of the characters of the torus.
  exact hw.symm

end StabilizerAutHom

section PinnedAutHom

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u} [CommRing R]
  [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {p : Pinning R H r}
  (M : p.torus.RootModel p.borel b)

/-- The automorphism of the root datum induced by a pinned automorphism preserves the base. -/
theorem stabilizerAutHom_inclusion_mem_basedAut (σ : p.pinnedAut) :
    M.stabilizerAutHom (Subgroup.inclusion p.pinnedAut_le_stabilizerAut σ) ∈ b.basedAut := by
  obtain ⟨e, he, he'⟩ := M.exists_equiv_map_eq_of_pinning_comapOfIso_eq_reindex M
    (p.comapOfIso_eq_reindex_characterAction σ)
  have h : M.stabilizerAutHom (Subgroup.inclusion p.pinnedAut_le_stabilizerAut σ) = e := by
    rw [stabilizerAutHom_eq_iff, Subgroup.coe_inclusion,
      p.comapOfIso_torus_eq_reindex_characterAction]
    exact congrArg _ ((M.eq_characterCongr_iff M).mpr fun x ↦ by simp [he'])
  rw [h]
  exact RootPairing.Base.mem_basedAut_iff_map_eq.mpr he

/-- **The based automorphism of a pinned automorphism**, over any base ring with connected spectrum:
the automorphism of the based root datum with the same action on the weight lattice
(`TauCeti.SplitMaximalTorus.RootModel.characterEquiv_pinnedAutHom_smul`). It is the restriction of
`TauCeti.SplitMaximalTorus.RootModel.stabilizerAutHom`. -/
noncomputable def pinnedAutHom : p.pinnedAut →* b.basedAut :=
  (M.stabilizerAutHom.comp (Subgroup.inclusion p.pinnedAut_le_stabilizerAut)).codRestrict
    b.basedAut M.stabilizerAutHom_inclusion_mem_basedAut

/-- The based automorphism of a pinned automorphism is the automorphism of the root datum which it
induces as an automorphism preserving the torus. -/
theorem coe_pinnedAutHom (σ : p.pinnedAut) :
    (M.pinnedAutHom σ : P.Aut) =
      M.stabilizerAutHom (Subgroup.inclusion p.pinnedAut_le_stabilizerAut σ) :=
  (rfl)

/-- The based automorphism of a pinned automorphism acts on the weight lattice as the pinned
automorphism acts on the characters of the torus. -/
@[simp]
theorem characterEquiv_pinnedAutHom_smul (σ : p.pinnedAut) (x : X) :
    M.characterEquiv ((M.pinnedAutHom σ : P.Aut) • x) =
      (p.characterAction σ).toAdd (M.characterEquiv x) := by
  rw [coe_pinnedAutHom, characterEquiv_stabilizerAutHom_smul, p.torus_characterAction_inclusion]

/-- The differential of a pinned automorphism permutes the simple root vectors as the inverse of its
based automorphism permutes the simple roots. -/
@[simp↓]
theorem dualCotangentMap_simpleRootVector (σ : p.pinnedAut) (i : b.support) :
    Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom (M.simpleRootVector i) =
      M.simpleRootVector ((b.basedAutSupportPerm (M.pinnedAutHom σ)).symm i) := by
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector, p.dualCotangentMap_rootVector]
  refine congrArg p.rootVector (Subtype.ext ?_)
  rw [AddEquiv.symm_apply_eq, ← characterEquiv_pinnedAutHom_smul,
    ← RootPairing.Equiv.root_indexEquiv_eq_smul]
  simp

end PinnedAutHom

/-- Over a domain of characteristic zero, a pinned automorphism is determined by its based
automorphism. -/
theorem pinnedAutHom_injective {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u}
    [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base}
    {p : Pinning R H r} (M : p.torus.RootModel p.borel b) :
    Function.Injective M.pinnedAutHom := fun σ τ h ↦ p.characterAction_injective <| by
  refine Multiplicative.toAdd.injective (AddEquiv.ext fun α ↦ ?_)
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective α
  rw [← characterEquiv_pinnedAutHom_smul, ← characterEquiv_pinnedAutHom_smul, h]

section PinnedAut

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- Over a field of characteristic zero, every based automorphism of the root datum comes from a
pinned automorphism of the group, by the isomorphism theorem. -/
theorem pinnedAutHom_surjective : Function.Surjective M.pinnedAutHom := fun δ ↦ by
  obtain ⟨f, hf, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex M (δ : P.Aut)
    (RootPairing.Base.map_eq_of_mem_basedAut δ.property)
  let σ : p.pinnedAut := ⟨.of f, p.mem_pinnedAut_iff.mpr ⟨_, hf⟩⟩
  refine ⟨σ, Subtype.ext ?_⟩
  rw [coe_pinnedAutHom, stabilizerAutHom_eq_iff, Subgroup.coe_inclusion]
  exact (p.comapOfIso_torus f).symm.trans (by rw [hf, Pinning.reindex_torus])

/-- **The pinned automorphisms of a reductive group are the based automorphisms of its root datum**,
over a field of characteristic zero. The equivalence is the homomorphism
`TauCeti.SplitMaximalTorus.RootModel.pinnedAutHom`. -/
noncomputable def pinnedAutEquiv : p.pinnedAut ≃* b.basedAut :=
  .ofBijective M.pinnedAutHom ⟨M.pinnedAutHom_injective, M.pinnedAutHom_surjective⟩

/-- The equivalence of pinned and based automorphisms is `pinnedAutHom`. -/
@[simp]
theorem pinnedAutEquiv_apply (σ : p.pinnedAut) : M.pinnedAutEquiv σ = M.pinnedAutHom σ :=
  MulEquiv.ofBijective_apply ..

/-- The based automorphism of the pinned automorphism attached to `δ` is `δ`. -/
@[simp]
theorem pinnedAutHom_pinnedAutEquiv_symm (δ : b.basedAut) :
    M.pinnedAutHom (M.pinnedAutEquiv.symm δ) = δ := by
  rw [← pinnedAutEquiv_apply, MulEquiv.apply_symm_apply]

/-- A pinned automorphism is the one attached to its based automorphism. -/
@[simp]
theorem pinnedAutEquiv_symm_pinnedAutHom (σ : p.pinnedAut) :
    M.pinnedAutEquiv.symm (M.pinnedAutHom σ) = σ := by
  rw [← pinnedAutEquiv_apply, MulEquiv.symm_apply_apply]

/-- The pinned automorphism of a based automorphism `δ` acts on the characters of the torus as `δ`
acts on the weight lattice. -/
@[simp]
theorem toAdd_characterAction_pinnedAutEquiv_symm_apply (δ : b.basedAut) (x : X) :
    (p.characterAction (M.pinnedAutEquiv.symm δ)).toAdd (M.characterEquiv x) =
      M.characterEquiv ((δ : P.Aut) • x) := by
  rw [← characterEquiv_pinnedAutHom_smul, pinnedAutHom_pinnedAutEquiv_symm]

end PinnedAut

end TauCeti.SplitMaximalTorus.RootModel
