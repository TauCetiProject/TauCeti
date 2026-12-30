/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.Integration
import TauCeti.Algebra.Lie.Reductive.Pinning
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# The isomorphism theorem for pinned reductive groups

Let `G` and `G'` be split reductive groups over a field of characteristic zero with pinnings `p` and
`q`, and let their based root data `(P, b)` and `(Q, c)` be realized on the tori of the pinnings by
root models (`TauCeti.SplitMaximalTorus.RootModel`). This file proves that every isomorphism
`(P, b) ≃ (Q, c)` is induced by exactly one isomorphism of the groups which matches the pinnings.
Conversely, over any field, an isomorphism matching the pinnings induces an isomorphism of the based
root data. For `G = G'` in characteristic zero this identifies the group of pinned automorphisms
with the group of automorphisms of the based root datum.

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

* `TauCeti.SplitMaximalTorus.RootModel.pinnedAutEquiv`: the pinned automorphisms are the based
  automorphisms of the root datum.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_comapOfIso_eq_reindex`: the isomorphism theorem.
* `TauCeti.SplitMaximalTorus.RootModel.exists_equiv_of_comapOfIso_eq_reindex`: an isomorphism of
  pinned groups induces an isomorphism of based root data.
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

/-- The coordinate isomorphism of `φ` is reindexing along `φ`, as a bialgebra homomorphism. -/
private theorem hom_characterCoordinateRingIso_hom_eq (k : Type u) [CommRing k] {r : ℕ}
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (SplitTorus.characterCoordinateRingIso k φ).hom.hom =
      MonoidAlgebra.mapDomainBialgHom k (AddEquiv.toMultiplicative φ).toMonoidHom := by
  rw [SplitTorus.hom_characterCoordinateRingIso_hom]
  ext; simp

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
  have := M.finite_index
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
    DiagonalizableGroup.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ)
        (T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom).hom
        (v ∘ₗ N.characterEquiv.symm.toLinearMap) = M.torusVector v := by
  rw [CommHopfAlgCat.hom_comp, hom_characterCoordinateRingIso_hom_eq, torusVector_apply]
  refine (DiagonalizableGroup.tangentVector_mapDomainBialgHom_comp
    (X := ULift.{u} (Fin r) →₀ ℤ) (Y := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
    (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv.toAddMonoidHom _).trans ?_
  congr 1
  ext
  simp

/-- The isomorphism with prescribed differential and prescribed restriction to the torus. -/
private theorem exists_iso :
    ∃ e : H ≅ L, e.hom ≫ q.torus.coordinateMap = p.torus.coordinateMap ≫
        (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom ∧
      ∀ i, Derivation.dualCotangentMap e.hom.hom (N.simpleRootVector i) =
        M.simpleRootVector i := by
  obtain ⟨θ, hθ, hθ'⟩ := M.exists_lieEquiv N
  obtain ⟨e, ⟨he, he'⟩, -⟩ := q.torus.existsUnique_iso_derivationCompLieHom_eq
    q.reductive.reductiveCommHopfAlgProperty
    p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected
    ((Derivation.cotangentDualLieEquiv.symm.trans θ).trans Derivation.cotangentDualLieEquiv)
    (p.torus.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso k
          (M.characterEquiv.symm.trans N.characterEquiv).toAddEquiv).hom)
    (CommHopfAlgCat.comp_iso_hom_surjective p.torus.surjective _) (by
      refine LieHom.ext fun d ↦ ?_
      obtain ⟨c, rfl⟩ := (DiagonalizableGroup.tangentLinearEquiv k
        (ULift.{u} (Fin r) →₀ ℤ) k).symm.surjective d
      obtain ⟨v, rfl⟩ : ∃ v : X →ₗ[ℤ] k, v ∘ₗ N.characterEquiv.symm.toLinearMap = c :=
        ⟨c ∘ₗ N.characterEquiv.toLinearMap, by ext; simp⟩
      have h := tangentVector_comp_characterCoordinateRingIso M N v
      rw [← hθ, torusVector_apply] at h
      have h' := congrArg (Derivation.cotangentLinearEquiv (B := k)) h
      rw [DiagonalizableGroup.cotangentLinearEquiv_tangentVector] at h'
      rw [LieHom.comp_apply, derivationCompLieHom_apply, derivationCompLieHom_apply]
      refine Eq.trans ?_ h'.symm
      rw [LieEquiv.coe_toLieHom, LieEquiv.trans_apply, LieEquiv.trans_apply,
        Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentDualLieEquiv_symm_apply,
        ← DiagonalizableGroup.cotangentLinearEquiv_tangentVector, LinearEquiv.symm_apply_apply])
  refine ⟨e, he', fun i ↦ ?_⟩
  apply (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).injective
  rw [Derivation.cotangentLinearEquiv_dualCotangentMap]
  have := LieHom.congr_fun he (Derivation.cotangentLinearEquiv (B := k) (N.simpleRootVector i))
  rw [derivationCompLieHom_apply] at this
  rw [this, LieEquiv.coe_toLieHom, LieEquiv.trans_apply, LieEquiv.trans_apply,
    Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentDualLieEquiv_symm_apply,
    LinearEquiv.symm_apply_apply, hθ']

/-- The existence part of the isomorphism theorem, for two models of the same based root datum. -/
private theorem exists_comapOfIso_eq_reindex :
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
  · refine borel_eq_of_isSimpleRoot_iff p.reductive.reductiveCommHopfAlgProperty
      (q.comapOfIso e).torus (q.comapOfIso e).isBorel (q.comapOfIso e).borel_le_torus
      (Pinning.isBorel _) (htorus ▸ Pinning.borel_le_torus _) fun α ↦ ?_
    rw [q.isSimpleRoot_comapOfIso_iff, htorus, p.isSimpleRoot_reindex_iff, hsimple]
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
theorem existsUnique_comapOfIso_eq_reindex {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {Q : RootDatum ι' X' Y'} {c : Q.Base} (M : p.torus.RootModel p.borel b)
    (N : q.torus.RootModel q.borel c) (e : P.Equiv Q) (h : b.map e = c) :
    ∃! f : H ≅ L, q.comapOfIso f = p.reindex
      (M.characterEquiv.symm.trans (e.weightEquiv.trans N.characterEquiv)).toAddEquiv := by
  obtain ⟨f, hf⟩ := (M.map e h).exists_comapOfIso_eq_reindex N
  rw [map_characterEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_assoc] at hf
  exact ⟨f, hf, fun f' hf' ↦ q.comapOfIso_injective (hf'.trans hf.symm)⟩

end CharZero

section Converse

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {k : Type u} [Field k] {H L : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] [Algebra.FiniteType k L] [Algebra.Smooth k L]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {p : Pinning k H r} {q : Pinning k L r}

omit [Algebra.Smooth k L] in
/-- The action on characters of an isomorphism matching two tori conjugates a root reflection for
the first torus to an element of the Weyl group of the second. -/
private theorem congr_reflection_mem_weylGroup {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
    {T' : SplitMaximalTorus k L r} (M : T.RootModel B b) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : T'.comapOfIso f = T.reindex φ) (i : ι) :
    MulAut.congr (AddEquiv.toMultiplicative φ)
        (AddEquiv.toMultiplicative (M.characterEquiv.symm.trans
          ((P.reflection i).trans M.characterEquiv)).toAddEquiv) ∈
      BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T'.coordinateMap.hom
        T'.surjective := by
  refine (BialgHom.mulAutCongr_mem_weylGroup_iff (f := CommHopfAlgCat.ofIso f)
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom T.surjective ?_).mpr ?_
  · rw [← hom_comapOfIso_coordinateMap, h, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
      hom_characterCoordinateRingIso_hom_eq]
  · convert (M.weylGroupEquiv.symm (RootPairing.weylGroup.ofIdx P i)).property
    refine MulEquiv.ext fun χ ↦ ?_
    obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
    refine Eq.trans ?_ (M.weylGroupEquiv_symm_apply _ x).symm
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
    exact congrArg (fun y ↦ Multiplicative.ofAdd (M.characterEquiv (P.reflection i y)))
      (M.characterEquiv.symm_apply_apply x)

/-- The action on characters of an isomorphism matching two tori carries the roots to the roots. -/
private theorem image_range_root_eq {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
    {T' : SplitMaximalTorus k L r} {B' : HopfIdeal k L} (M : T.RootModel B b)
    (N : T'.RootModel B' c) {f : H ≅ L}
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

/-- **An isomorphism of pinned groups induces an isomorphism of based root data**, over any field.
If `f` matches the pinnings and acts on the characters of the tori by `φ`, then `φ` comes from an
equivalence of root data which carries the base to the base. -/
theorem exists_equiv_of_comapOfIso_eq_reindex (M : p.torus.RootModel p.borel b)
    (N : q.torus.RootModel q.borel c) {f : H ≅ L}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)}
    (h : q.comapOfIso f = p.reindex φ) :
    ∃ e : P.Equiv Q, b.map e = c ∧
      e.weightEquiv = M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm) := by
  have htorus : q.torus.comapOfIso f = p.torus.reindex φ := by
    rw [← Pinning.comapOfIso_torus, h, Pinning.reindex_torus]
  let W := BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    q.torus.coordinateMap.hom q.torus.surjective
  have : Finite W := BialgHom.finite_weylGroup _ _
  -- The automorphisms of the weight lattice of `Q`, as automorphisms of the characters.
  let ψ : (X' ≃ₗ[ℤ] X') →* MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :=
    .mk' (fun a ↦ AddEquiv.toMultiplicative
      (N.characterEquiv.symm.trans (a.trans N.characterEquiv)).toAddEquiv) fun a a' ↦ by
        ext; simp
  have hψ : Function.Injective ψ := fun a a' haa' ↦ LinearEquiv.ext fun x ↦ by
    simpa [ψ] using DFunLike.congr_fun haa' (.ofAdd (N.characterEquiv x))
  obtain ⟨e, he⟩ := RootPairing.exists_weightEquiv_eq_of_conj_mem P Q hψ W
    (g := M.characterEquiv.trans (φ.toIntLinearEquiv.trans N.characterEquiv.symm))
    (fun i ↦ by
      convert M.congr_reflection_mem_weylGroup htorus i
      ext
      simp [ψ])
    (fun j ↦ by
      convert N.congr_reflection_mem_weylGroup (f := .refl _) (φ := .refl _)
        (by rw [comapOfIso_refl, reindex_refl]) j
      ext
      simp [ψ])
    (M.image_range_root_eq N htorus)
  refine ⟨e, ?_, he⟩
  classical
  ext j
  obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
  have hi : N.characterEquiv (Q.root (e.indexEquiv i)) = φ (M.characterEquiv (P.root i)) := by
    rw [(LinearEquiv.symm_apply_eq _).mp (e.weightEquiv_symm_root i), he]
    simp
  rw [RootPairing.Base.support_map_eq, e.indexEquiv.injective.mem_finset_image,
    ← M.isSimpleRoot_root_iff, ← N.isSimpleRoot_root_iff, hi, ← q.isSimpleRoot_comapOfIso_iff f, h,
    p.isSimpleRoot_reindex_iff, φ.symm_apply_apply]

end Converse

section PinnedAut

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

omit [CharZero k] in
/-- The action of a pinned automorphism on the characters is a based automorphism. -/
private theorem exists_basedAut (σ : p.pinnedAut) :
    ∃ e : b.basedAut, ∀ x, M.characterEquiv ((e : P.Aut) • x) =
      (p.characterAction σ).toAdd (M.characterEquiv x) := by
  obtain ⟨e, he, he'⟩ :=
    M.exists_equiv_of_comapOfIso_eq_reindex M (p.comapOfIso_eq_reindex_characterAction σ)
  refine ⟨⟨e, RootPairing.Base.mem_basedAut_iff_map_eq.mpr he⟩, fun x ↦ ?_⟩
  rw [Subgroup.coe_mk, ← RootPairing.Equiv.weightHom_apply_eq_smul,
    RootPairing.Equiv.weightHom_apply, he']
  simp

omit [CharZero k] in
/-- The homomorphism underlying `pinnedAutEquiv`. -/
private noncomputable def pinnedAutHom : p.pinnedAut →* b.basedAut :=
  .mk' (fun σ ↦ (M.exists_basedAut σ).choose) fun σ τ ↦ by
    refine Subtype.ext (eq_of_smul_eq_smul fun x : X ↦ M.characterEquiv.injective ?_)
    rw [(M.exists_basedAut _).choose_spec, Subgroup.coe_mul, mul_smul,
      (M.exists_basedAut σ).choose_spec, (M.exists_basedAut τ).choose_spec, map_mul]
    simp

omit [CharZero k] in
private theorem characterEquiv_pinnedAutHom_smul (σ : p.pinnedAut) (x : X) :
    M.characterEquiv ((M.pinnedAutHom σ : P.Aut) • x) =
      (p.characterAction σ).toAdd (M.characterEquiv x) :=
  (M.exists_basedAut σ).choose_spec x

private theorem bijective_pinnedAutHom : Function.Bijective M.pinnedAutHom := by
  refine ⟨fun σ τ h ↦ p.characterAction_injective ?_, fun δ ↦ ?_⟩
  · refine Multiplicative.toAdd.injective (AddEquiv.ext fun α ↦ ?_)
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective α
    rw [← characterEquiv_pinnedAutHom_smul, ← characterEquiv_pinnedAutHom_smul, h]
  · obtain ⟨f, hf, -⟩ := M.existsUnique_comapOfIso_eq_reindex M (δ : P.Aut)
      (RootPairing.Base.map_eq_of_mem_basedAut δ.property)
    let σ : p.pinnedAut := ⟨Aut.isoEquiv.symm f, p.mem_pinnedAut_iff.mpr ⟨_, hf⟩⟩
    refine ⟨σ, Subtype.ext (eq_of_smul_eq_smul fun x : X ↦ M.characterEquiv.injective ?_)⟩
    rw [characterEquiv_pinnedAutHom_smul, (p.toAdd_characterAction_eq_iff (σ := σ)).mpr hf,
      ← RootPairing.Equiv.weightHom_apply_eq_smul, RootPairing.Equiv.weightHom_apply]
    simp

/-- **The pinned automorphisms of a reductive group are the based automorphisms of its root datum**,
over a field of characteristic zero. A pinned automorphism `σ` corresponds to its action on the
weight lattice, `TauCeti.SplitMaximalTorus.RootModel.characterEquiv_pinnedAutEquiv_smul`. -/
noncomputable def pinnedAutEquiv : p.pinnedAut ≃* b.basedAut :=
  .ofBijective M.pinnedAutHom M.bijective_pinnedAutHom

/-- The based automorphism of a pinned automorphism acts on the weight lattice as the pinned
automorphism acts on the characters of the torus. -/
@[simp]
theorem characterEquiv_pinnedAutEquiv_smul (σ : p.pinnedAut) (x : X) :
    M.characterEquiv ((M.pinnedAutEquiv σ : P.Aut) • x) =
      (p.characterAction σ).toAdd (M.characterEquiv x) :=
  M.characterEquiv_pinnedAutHom_smul σ x

/-- The pinned automorphism of a based automorphism `δ` acts on the characters of the torus as `δ`
acts on the weight lattice. -/
@[simp]
theorem characterAction_pinnedAutEquiv_symm (δ : b.basedAut) (x : X) :
    (p.characterAction (M.pinnedAutEquiv.symm δ)).toAdd (M.characterEquiv x) =
      M.characterEquiv ((δ : P.Aut) • x) := by
  rw [← characterEquiv_pinnedAutEquiv_smul, MulEquiv.apply_symm_apply]

/-- The differential of a pinned automorphism permutes the simple root vectors as the inverse of its
based automorphism permutes the simple roots. -/
theorem dualCotangentMap_simpleRootVector (σ : p.pinnedAut) (i : b.support) :
    Derivation.dualCotangentMap (σ : Aut H).asIso.hom.hom (M.simpleRootVector i) =
      M.simpleRootVector ((b.basedAutSupportPerm (M.pinnedAutEquiv σ)).symm i) := by
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector, p.dualCotangentMap_rootVector]
  refine congrArg p.rootVector (Subtype.ext ?_)
  rw [AddEquiv.symm_apply_eq, ← characterEquiv_pinnedAutEquiv_smul,
    ← RootPairing.Equiv.root_indexEquiv_eq_smul]
  simp

end PinnedAut

end TauCeti.SplitMaximalTorus.RootModel
