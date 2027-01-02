/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Conjugation
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The absolute root datum of a split reductive group

Let `G = Spec H` be a reductive group over a field `k` with a chosen split maximal torus
`T : SplitMaximalTorus k H r`. This file constructs an absolute root datum of `G` from a based root
datum `Ψ` with weight lattice `ℤʳ`, given two facts over `k`:

* the roots of `Ψ` are the nontrivial adjoint weights of `T`;
* each reflection in a simple root of `Ψ` is induced by a `k`-point normalizing `T`.

These facts determine the roots and coroots over the algebraic closure. The reflections in the other
roots are products of the simple ones, so no point has to be found for them.

The absolute Galois group acts trivially on such an absolute root datum and on the root datum of the
torus, because all characters of `T` are defined over `k`. By
`RootPairing.dualGaloisAction_one`, it also acts trivially on the dual root datum.

Conversely, every absolute root datum of a reductive group over `k` comes from a root datum of a
split maximal torus over the algebraic closure, in the same sense.

## Main definitions

* `TauCeti.AbsoluteRootData.ofSplit`: the absolute root datum of a split reductive group.

## Main results

* `TauCeti.AbsoluteRootData.galoisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.basedGaloisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.torusGaloisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.splittingAction_ofSplit`: the actions of the Galois groups are trivial.
* `TauCeti.AbsoluteRootData.exists_splitMaximalTorus_baseChange`: the split maximal torus over the
  algebraic closure given by an absolute root datum.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  {ι Y : Type*} [AddCommGroup Y]

variable (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
  (Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (b : Ψ.Base)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (Ψ.root i)) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hrefl : ∀ i ∈ b.support, ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x))

/-- **The absolute root datum of a split reductive group** `G`, constructed from a split maximal
torus `T` and a based root datum `Ψ` with weight lattice `ℤʳ` whose roots are the nontrivial
adjoint weights of `T` over the ground field, and whose simple reflections are induced by rational
points normalizing `T`. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofSplit : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y where
  reductive := hH
  torus := T.definingIdeal
  isMaximalTorus_baseChange := T.isMaximalTorus_geometricFiber (AlgebraicClosure k)
  rootDatum := Ψ
  isReduced := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    exact b.isReduced
  base := b
  characterEquiv := T.characterEquiv
  image_range_root := by
    rw [← T.image_characterEquiv_eq_absoluteRoots, ← hroot]
    -- Taking preimages under the type tag `Multiplicative.ofAdd` undoes taking images.
    rw [Set.range_comp' Multiplicative.ofAdd, Equiv.preimage_image]
  exists_reflection i := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    -- The simple reflections generate the Weyl group, which contains the reflection in `i`.
    obtain ⟨w, hw, h⟩ := BialgHom.exists_mem_weylGroup_forall_ofAdd_smul
      (M := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom T.surjective b hrefl
      (RootPairing.weylGroup.ofIdx Ψ i)
    obtain ⟨w', hw', h'⟩ := T.exists_mem_absoluteWeylGroup _ hw
    refine ⟨w', hw', fun x ↦ ?_⟩
    rw [← h', h, toAdd_ofAdd, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
  splittingField := ⊥
  split := T.splitTorus_quotient.baseChange _

@[simp]
theorem torus_ofSplit : (ofSplit hH T Ψ b hroot hrefl).torus = T.definingIdeal := (rfl)

@[simp]
theorem rootDatum_ofSplit : (ofSplit hH T Ψ b hroot hrefl).rootDatum = Ψ := (rfl)

@[simp]
theorem base_ofSplit : (ofSplit hH T Ψ b hroot hrefl).base = b := (rfl)

@[simp]
theorem characterEquiv_ofSplit :
    (ofSplit hH T Ψ b hroot hrefl).characterEquiv = T.characterEquiv := (rfl)

@[simp]
theorem splittingField_ofSplit : (ofSplit hH T Ψ b hroot hrefl).splittingField = ⊥ := (rfl)

/-- **The absolute Galois group acts trivially on the based root datum of a split group.** -/
@[simp]
theorem galoisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).galoisAction = 1 :=
  galoisAction_eq_one_of_split _ T.splitTorus_quotient

/-- The Galois action on the based root datum of a split group, with values in the based
automorphisms, is trivial. -/
@[simp]
theorem basedGaloisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).basedGaloisAction = 1 :=
  MonoidHom.ext fun σ ↦ Subtype.ext <| by
    rw [coe_basedGaloisAction_apply, galoisAction_ofSplit, one_apply, one_apply,
      OneMemClass.coe_one]

/-- The absolute Galois group acts trivially on the root datum of a split maximal torus. -/
@[simp]
theorem torusGaloisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).torusGaloisAction = 1 :=
  torusGaloisAction_eq_one_of_split_self _ T.splitTorus_quotient

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).splittingAction = 1 :=
  splittingAction_eq_one_of_split _ T.splitTorus_quotient

/-! ### The split maximal torus over the algebraic closure -/

variable {X : Type*} [AddCommGroup X] (D : AbsoluteRootData H ι X Y)

/-- **An absolute root datum is a root datum of a split maximal torus over the algebraic closure.**
The torus of an absolute root datum `D` becomes a split maximal torus `T` over the algebraic
closure. There is an identification `e` of the weights of `D` with the characters of `T` under which
the roots are the nontrivial adjoint weights, and the reflections are induced by points normalizing
`T`. -/
theorem exists_splitMaximalTorus_baseChange :
    ∃ (T : SplitMaximalTorus (AlgebraicClosure k)
        (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) (Module.finrank ℤ X))
      (e : X ≃ₗ[ℤ] (ULift.{u} (Fin (Module.finrank ℤ X)) →₀ ℤ)),
      T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) D.torus ∧
      (Set.range fun i ↦ Multiplicative.ofAdd (e (D.rootDatum.root i))) =
          Derivation.nontrivialAdjointWeights T.coordinateMap.hom ∧
        ∀ i, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
          ∀ x, w (Multiplicative.ofAdd (e x)) =
            Multiplicative.ofAdd (e (D.rootDatum.reflection i x)) := by
  have := D.module_free
  have := D.module_finite
  let e : X ≃ₗ[ℤ] (ULift.{u} (Fin (Module.finrank ℤ X)) →₀ ℤ) :=
    ((Module.finBasis ℤ X).reindex Equiv.ulift.symm).repr
  let u : CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      Multiplicative (ULift.{u} (Fin (Module.finrank ℤ X)) →₀ ℤ) :=
    AddEquiv.toMultiplicativeRight (D.characterEquiv.symm.trans e).toAddEquiv
  have hu (x : X) : u (D.characterEquiv x).toMul = .ofAdd (e x) := by
    simp [u]
  let π := (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
    u).toBialgHom.comp D.torusRestriction
  have hπ : Function.Surjective π :=
    (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
      u).surjective.comp D.torusRestriction_surjective
  have hker : HopfIdeal.kerOfSurjective π hπ =
      CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) D.torus := by
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, ← D.torusRestriction_eq_zero_iff]
    exact (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure k) (AlgebraicClosure k)
      u).map_eq_zero_iff
  refine ⟨⟨_root_.CommHopfAlgCat.ofHom π, hπ, fun K _ _ _ ↦ ?_⟩, e, ?_, ?_, fun i ↦ ?_⟩
  · exact hker ▸ D.isMaximalTorus_baseChange.baseChange K
  · refine .trans (HopfIdeal.ext fun x ↦ ?_) hker
    rw [SplitMaximalTorus.mem_definingIdeal, HopfIdeal.mem_kerOfSurjective,
      _root_.CommHopfAlgCat.hom_ofHom]
  · ext χ
    obtain ⟨χ, rfl⟩ := u.surjective χ
    have hχ := D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)
    rw [toMul_ofMul, ← torusRestriction_def, D.mem_absoluteRoots_iff] at hχ
    refine Iff.trans ?_ (hχ.trans (u.mem_nontrivialAdjointWeights_domCongr_iff _ χ).symm)
    exact exists_congr fun i ↦ by
      dsimp only
      rw [← hu, u.injective.eq_iff, ← Additive.toMul.injective.eq_iff, toMul_ofMul]
  · have hw := D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
    rw [HopfIdeal.absoluteWeylGroup_def] at hw
    refine ⟨_, ((BialgHom.isConjugationEquiv_domCongr D.torusRestriction
      u).symm_trans_trans_mem_weylGroup_iff (w := D.characterMulEquiv D (D.rootDatum.reflection i))
        D.torusRestriction_surjective hπ).mpr (by simpa only [torusRestriction_def] using hw),
      fun x ↦ ?_⟩
    have hx : u (D.characterMulEquiv D (D.rootDatum.reflection i) (u.symm (.ofAdd (e x)))) =
        .ofAdd (e (D.rootDatum.reflection i x)) := by
      rw [← hu, MulEquiv.symm_apply_apply, D.characterMulEquiv_apply, hu]
    exact hx

end TauCeti.AbsoluteRootData
