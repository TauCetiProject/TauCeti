/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.InnerTwist
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting

/-!
# Transport of an absolute root datum along an isomorphism over the algebraic closure

Let `G` be a reductive group and `G'` an affine group of finite type over a field `k`, let
`ψ : G ≃ G'` be an isomorphism over an algebraic closure, and let `T'` be a torus of `G'` over `k`
which is maximal over the algebraic closure. An absolute root datum `D` of `G` gives one of `G'`
with torus `T'`: a conjugate of `ψ` carries the torus of `D` to `T'`, and so identifies the root
datum of `D` with that of `T'`. The new absolute root datum has the same root datum and the same
base as `D`, and the canonical comparison through `ψ` is the identity.

The Galois actions on the based root datum are different in general, because `ψ` is not defined over
`k`. They agree if `G'` is an inner twist of `G` through `ψ`.

## Main definitions

* `TauCeti.AbsoluteRootData.transport`: the absolute root datum of `G'`.

## Main results

* `TauCeti.AbsoluteRootData.comparison_transport`: the canonical comparison with `D` is the
  identity.
* `TauCeti.AbsoluteRootData.galoisAction_transport` and
  `TauCeti.AbsoluteRootData.basedGaloisAction_transport`: for an inner twist, the Galois action is
  that of `D`.
* `TauCeti.AbsoluteRootData.exists_torus_eq_rootDatum_eq`: existence, without a choice of the
  splitting field.

## References

* A. Borel, *Automorphic L-functions*, §1.
* T. A. Springer, *Reductive groups*, §3.2.
-/

public section

open CategoryTheory RootPairing TauCeti.GaloisPoints

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  {e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj}
  {T' : HopfIdeal k H'.obj}
  (hT' : HopfIdeal.IsMaximalTorus (AlgebraicClosure k)
    (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H').obj
    (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T'))
  {u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H'.obj T')}
  (hu : HopfIdeal.IsCharacterConjugation e D.isTorus hT'.of_baseChange_of_isAlgebraic.torus u)
  (E : FiniteGaloisIntermediateField k (AlgebraicClosure k))
  (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E)
    (FiniteTypeCommHopfAlgCat.quotient H' T')))

/-- **Transport of an absolute root datum.** Let `e` be the coordinate map of an isomorphism
`ψ : G ≃ G'` over the algebraic closure, and let `T'` be a torus of `G'` which is maximal over the
algebraic closure and which splits over `E`. Let `u` be an isomorphism from the characters of the
torus of `D` to those of `T'` which is induced by conjugation through `ψ`; it exists by
`TauCeti.HopfIdeal.exists_isCharacterConjugation`. This is the absolute root datum of `G'` with
torus `T'`, with the root datum and the base of `D`, and with characters identified through `u`. The
group `G'` is reductive because `G` is. -/
@[expose]
noncomputable def transport : AbsoluteRootData H' ι X Y where
  reductive := by
    exact .of_baseChange <| (reductiveCommHopfAlgProperty _).prop_of_iso
      (ObjectProperty.isoMk _ e.symm) (D.reductive.baseChange (K := AlgebraicClosure k))
  torus := T'
  isMaximalTorus_baseChange := hT'
  rootDatum := D.rootDatum
  isReduced := D.isReduced
  base := D.base
  characterEquiv := D.characterEquiv.trans (MulEquiv.toAdditive u).toIntLinearEquiv
  image_range_root := by
    ext χ
    obtain ⟨χ, rfl⟩ := (MulEquiv.toAdditive u).surjective χ
    have h := hu.apply_mem_absoluteRoots_iff (χ := χ.toMul)
    rw [ofMul_toMul, D.mem_absoluteRoots_iff] at h
    refine Iff.trans ?_ h.symm
    simp
  exists_reflection i := by
    have h := (hu.symm.trans (HopfIdeal.isCharacterConjugation_self_iff.mpr
      (D.characterMulEquiv_reflection_mem_absoluteWeylGroup i))).trans hu
    rw [Iso.refl_trans, Iso.self_symm_id] at h
    exact ⟨_, HopfIdeal.isCharacterConjugation_self_iff.mp h, fun x ↦ by simp⟩
  splittingField := E
  split := hE

@[simp]
theorem torus_transport : (D.transport hT' hu E hE).torus = T' := (rfl)

@[simp]
theorem splittingField_transport : (D.transport hT' hu E hE).splittingField = E := (rfl)

/-- The transported absolute root datum has the same root datum. -/
@[simp]
theorem rootDatum_transport : (D.transport hT' hu E hE).rootDatum = D.rootDatum := (rfl)

/-- The transported absolute root datum has the same base. -/
@[simp]
theorem base_transport : (D.transport hT' hu E hE).base = D.base := (rfl)

/-- The character of a weight of the transported absolute root datum is the image under `u` of its
character for `D`. -/
@[simp]
theorem characterEquiv_transport_apply (x : X) :
    (D.transport hT' hu E hE).characterEquiv x = .ofMul (u (D.characterEquiv x).toMul) := (rfl)

/-- **The canonical comparison of an absolute root datum with its transport is the identity** of the
common root datum. -/
@[simp]
theorem comparison_transport :
    D.comparison (D.transport hT' hu E hE) e = Equiv.id D.rootDatum := by
  -- By definition, the torus, the root datum and the base of the transport are `T'`, `D.rootDatum`
  -- and `D.base`. So `u` and `hu` are statements about the characters of its torus, and
  -- `Equiv.id D.rootDatum` is an equivalence with its root datum.
  have hu' : D.characterMulEquiv (D.transport hT' hu E hE) (Equiv.id D.rootDatum).weightEquiv = u :=
    (congrArg _ Equiv.weightEquiv_id).trans <| (D.characterMulEquiv_eq_iff _).mpr fun x ↦
      congrArg Additive.toMul (D.characterEquiv_transport_apply hT' hu E hE x)
  exact comparison_eq_iff.mpr
    ⟨isConjugation_iff.mpr <| (congrArg (HopfIdeal.IsCharacterConjugation e _ _) hu').mpr hu,
      D.base.map_id.trans (D.base_transport hT' hu E hE).symm⟩

/-- The canonical comparison with the transport is the identity on the weights. -/
theorem weightEquiv_comparison_transport :
    (D.comparison (D.transport hT' hu E hE) e).weightEquiv = .refl ℤ X := by
  rw [comparison_transport]
  -- `rw` does not apply, because the target of the identity is the root datum of the transport,
  -- which is `D.rootDatum` by definition.
  exact Equiv.weightEquiv_id

/-- **The transport of an absolute root datum along an inner twist has the same Galois action** on
the based root datum. -/
@[simp]
theorem galoisAction_transport (h : IsInnerTwist e) :
    (D.transport hT' hu E hE).galoisAction = D.galoisAction := by
  rw [← D.autCongr_comparison_comp_galoisAction _ h, comparison_transport]
  -- The two root data are equal by definition, so the identity of `D.rootDatum` induces the
  -- identity between their automorphism groups.
  exact MonoidHom.ext fun σ ↦ DFunLike.congr_fun Equiv.autCongr_id (D.galoisAction σ)

/-- The transport of an absolute root datum along an inner twist has the same Galois action with
values in the based automorphisms. -/
@[simp]
theorem basedGaloisAction_transport (h : IsInnerTwist e) :
    (D.transport hT' hu E hE).basedGaloisAction = D.basedGaloisAction := by
  ext σ : 2
  rw [coe_basedGaloisAction_apply, galoisAction_transport D hT' hu E hE h]
  -- `rw` does not apply, because the coercion is that of the based automorphisms of the base of the
  -- transport, which is `D.base` by definition.
  exact (D.coe_basedGaloisAction_apply σ).symm

/-- The transport of an absolute root datum along an inner twist has the same Galois action on the
weights. -/
theorem galoisAction_transport_smul (h : IsInnerTwist e) (σ : Field.absoluteGaloisGroup k) (x : X) :
    (D.transport hT' hu E hE).galoisAction σ • x = D.galoisAction σ • x := by
  rw [galoisAction_transport D hT' hu E hE h]
  -- The two actions on `X` are those of the automorphisms of the root datum of the transport and of
  -- `D.rootDatum`, which are equal by definition.
  rfl

include hT' in
/-- **Every torus of `G'` which is maximal over the algebraic closure belongs to an absolute root
datum with the root datum of `D`**, if `G'` is isomorphic to `G` over the algebraic closure. -/
theorem exists_torus_eq_rootDatum_eq
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H'.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) :
    ∃ D' : AbsoluteRootData H' ι X Y, D'.torus = T' ∧ D'.rootDatum = D.rootDatum := by
  obtain ⟨u, hu⟩ := HopfIdeal.exists_isCharacterConjugation e D.isMaximalTorus_baseChange hT'
  obtain ⟨E, hE⟩ := hT'.of_baseChange_of_isAlgebraic.torus.exists_finiteGalois_split
  exact ⟨D.transport hT' hu E hE, D.torus_transport .., D.rootDatum_transport ..⟩

end TauCeti.AbsoluteRootData
