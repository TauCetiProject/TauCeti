/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Reductive
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Reductive.SpreadingOut
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Reductive integral models

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a number
field, and let `G = Spec H` be an affine group over `K`. An integral model of `G` away from a set
`S` of height one primes of `R` is *reductive* when it is a reductive group scheme over the
`S`-integers: it is smooth, and all its fibres over fields are connected reductive groups.

The generic fibre of a reductive model is `G`, so only reductive groups have reductive models. For
`K` of characteristic zero the converse holds away from finitely many places: every integral model
of a connected reductive group becomes reductive after a finite enlargement of `S`. The enlargement
cannot be avoided for a general model, as reductivity of the generic fibre says nothing about a
given closed fibre.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.IsReductive`: reductive integral models, with the fibrewise
  characterization `SIntegerModel.isReductive_iff`.
* `TauCeti.IntegralModel.SIntegerModel.finiteTypeGenericFiberIso`: the generic fibre of a model, as
  an isomorphism of Hopf algebras of finite type.
* `TauCeti.IntegralModel.SIntegerModel.IsReductive.genericFiber`: the generic fibre of a reductive
  model is reductive.
* `TauCeti.IntegralModel.SIntegerModel.IsReductive.enlarge`: reductive models stay reductive when
  `S` is enlarged.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_isReductive_enlarge`: every model of a
  reductive group becomes reductive after a finite enlargement of `S`.
* `TauCeti.IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive`: **a connected
  reductive group has a reductive model** away from every set of places containing a suitable finite
  set.
* `TauCeti.IntegralModel.SIntegerModel.isReductive_generalLinear`: the standard model of `GLₙ` is
  reductive, in every rank.
* `TauCeti.IntegralModel.SIntegerModel.not_isReductive_additiveGroup`: no model of `𝔾ₐ` is
  reductive.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.1.1 and Corollary 3.1.11.
-/

public section

open CategoryTheory IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H] {S : Set (HeightOneSpectrum R)}

/-- The coordinate Hopf algebra of an integral model, as a Hopf algebra of finite type over the
`S`-integers. -/
def finiteTypeCoord (M : SIntegerModel R K H S) :
    FiniteTypeCommHopfAlgCat.{u, u} (S.integer K) :=
  ⟨M.coord, have := M.finitePresentation
    inferInstanceAs (Algebra.FiniteType (S.integer K) M.coord)⟩

@[simp]
theorem finiteTypeCoord_obj (M : SIntegerModel R K H S) : M.finiteTypeCoord.obj = M.coord :=
  (rfl)

/-- The coordinate Hopf algebra of finite type of the enlargement of a model is the base change. -/
theorem finiteTypeCoord_enlarge (M : SIntegerModel R K H S) (S' : Set (HeightOneSpectrum R))
    [Algebra (S.integer K) (S'.integer K)] [IsScalarTower (S.integer K) (S'.integer K) K] :
    (M.enlarge S').finiteTypeCoord =
      FiniteTypeCommHopfAlgCat.baseChange (K := S'.integer K) M.finiteTypeCoord :=
  (rfl)

/-- The generic fibre of an integral model, as an isomorphism of Hopf algebras of finite type. -/
noncomputable def finiteTypeGenericFiberIso [Algebra.FiniteType K H] (M : SIntegerModel R K H S) :
    FiniteTypeCommHopfAlgCat.baseChange (K := K) M.finiteTypeCoord ≅
      FiniteTypeCommHopfAlgCat.of K H :=
  FiniteTypeCommHopfAlgCat.baseChangeIsoOfObjIso M.finiteTypeCoord_obj
    (B' := _root_.CommHopfAlgCat.of K H) rfl (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv)

/-- The isomorphism `finiteTypeGenericFiberIso` is the identification `genericFiberEquiv` of the
generic fibre of the model, up to the equality `finiteTypeCoord_obj` of coordinate algebras. -/
theorem finiteTypeGenericFiberIso_hom_hom [Algebra.FiniteType K H] (M : SIntegerModel R K H S) :
    M.finiteTypeGenericFiberIso.hom.hom =
      eqToHom (congrArg (CommHopfAlgCat.baseChange (K := K)) M.finiteTypeCoord_obj) ≫
        (_root_.CommHopfAlgCat.isoMk M.genericFiberEquiv).hom := by
  simp [finiteTypeGenericFiberIso]

/-- An integral model is reductive when it is a reductive group scheme over the `S`-integers, that
is smooth with connected reductive geometric fibres. -/
def IsReductive (M : SIntegerModel R K H S) : Prop :=
  reductiveCommHopfAlgPropertyOver (S.integer K) M.finiteTypeCoord

/-- An integral model is reductive when its coordinate Hopf algebra is reductive over the
`S`-integers. -/
theorem isReductive_def (M : SIntegerModel R K H S) :
    M.IsReductive ↔ reductiveCommHopfAlgPropertyOver (S.integer K) M.finiteTypeCoord :=
  .rfl

/-- An integral model is reductive exactly when its coordinate algebra is smooth over the
`S`-integers and all its fibres over fields are connected reductive groups. -/
theorem isReductive_iff (M : SIntegerModel R K H S) :
    M.IsReductive ↔ Algebra.Smooth (S.integer K) M.coord ∧
      ∀ (k : Type u) [Field k] [Algebra (S.integer K) k],
        reductiveCommHopfAlgProperty k
          (FiniteTypeCommHopfAlgCat.baseChange (K := k) M.finiteTypeCoord) :=
  ⟨fun h ↦ ⟨h.smooth, fun k _ _ ↦ h.fiber k⟩, fun h ↦
    (reductiveCommHopfAlgPropertyOver_iff _ _).mpr ⟨h.1, fun k _ _ _ ↦ h.2 k⟩⟩

/-- **The generic fibre of a reductive model is reductive.** -/
theorem IsReductive.genericFiber [Algebra.FiniteType K H] {M : SIntegerModel R K H S}
    (hM : M.IsReductive) :
    reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H) :=
  (reductiveCommHopfAlgProperty K).prop_of_iso M.finiteTypeGenericFiberIso
    ((isReductive_def M).mp hM |>.fiber K)

/-- **A reductive model stays reductive when the set of places is enlarged.** -/
theorem IsReductive.enlarge {M : SIntegerModel R K H S} (hM : M.IsReductive)
    (S' : Set (HeightOneSpectrum R)) [Algebra (S.integer K) (S'.integer K)]
    [IsScalarTower (S.integer K) (S'.integer K) K] : (M.enlarge S').IsReductive :=
  (isReductive_def _).mpr <| M.finiteTypeCoord_enlarge S' ▸
    reductiveCommHopfAlgPropertyOver.baseChange ((isReductive_def M).mp hM) (S'.integer K)

/-- **Every integral model of a reductive group is reductive outside finitely many places.** If the
generic fibre `Spec H` is a connected reductive group and `K` has characteristic zero, then the
enlargement of an integral model to any set of places containing a suitable finite set is
reductive. -/
theorem exists_finset_forall_isReductive_enlarge [CharZero K] [Algebra.FiniteType K H]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H))
    (M : SIntegerModel R K H S) :
    ∃ T : Finset (HeightOneSpectrum R), ∀ (S' : Set (HeightOneSpectrum R)), (T : Set _) ⊆ S' →
      ∀ [Algebra (S.integer K) (S'.integer K)] [IsScalarTower (S.integer K) (S'.integer K) K],
        (M.enlarge S').IsReductive := by
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_reductive_baseChange K M.finiteTypeCoord
    ((reductiveCommHopfAlgProperty K).prop_of_iso M.finiteTypeGenericFiberIso.symm hH)
  -- It suffices that the inverse of `a` is an `S'`-integer.
  obtain ⟨T, hT⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(a : K)⁻¹}
  refine ⟨T, fun S' hS' _ _ ↦ h (S'.integer K) ?_⟩
  refine .of_mul_eq_one ⟨(a : K)⁻¹, hT S' hS' (by simp)⟩ (Subtype.ext ?_)
  have hcoe : (algebraMap (S.integer K) (S'.integer K) a : K) = a :=
    (IsScalarTower.algebraMap_apply (S.integer K) (S'.integer K) K a).symm
  rw [MulMemClass.coe_mul, hcoe, OneMemClass.coe_one]
  exact mul_inv_cancel₀ (by simpa using ha)

/-- **A connected reductive group has a reductive model outside finitely many places.** Over the
fraction field `K` of a Dedekind domain, of characteristic zero, for instance over a number field, a
connected reductive group has a reductive integral model away from every set of places containing a
suitable finite set `T`, in particular over the ring of `T`-integers. -/
theorem exists_finset_forall_exists_isReductive [CharZero K] [Algebra.FiniteType K H]
    (hH : reductiveCommHopfAlgProperty K (FiniteTypeCommHopfAlgCat.of K H)) :
    ∃ T : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (T : Set _) ⊆ S →
      ∃ M : SIntegerModel R K H S, M.IsReductive := by
  obtain ⟨M⟩ := SIntegerModel.nonempty (R := R) (K := K) (H := H) ∅
  obtain ⟨T, hT⟩ := M.exists_finset_forall_isReductive_enlarge hH
  refine ⟨T, fun S hS ↦ ?_⟩
  let : Algebra ((∅ : Set (HeightOneSpectrum R)).integer K) (S.integer K) :=
    (Subalgebra.inclusion (Set.integer_mono K S.empty_subset)).toRingHom.toAlgebra
  have : IsScalarTower ((∅ : Set (HeightOneSpectrum R)).integer K) (S.integer K) K :=
    .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨M.enlarge S, hT S hS⟩

/-- **The standard model of `GLₙ` is reductive**, in every rank and away from every set of places.
-/
theorem isReductive_generalLinear (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ)
    (S : Set (HeightOneSpectrum R)) : (generalLinear K n S).IsReductive :=
  (reductiveCommHopfAlgPropertyOver (S.integer K)).prop_of_iso
    (ObjectProperty.isoMk _ (eqToIso (GeneralLinear.finiteTypeCoordinateHopfAlgebra_obj _ n)))
    (GeneralLinear.reductiveCommHopfAlgPropertyOver_finiteTypeCoordinateHopfAlgebra _ n)

/-- **No integral model of the additive group is reductive**, as its generic fibre is not. -/
theorem not_isReductive_additiveGroup (M : SIntegerModel R K (SymmetricAlgebra K K) S) :
    ¬ M.IsReductive := fun hM ↦
  AdditiveGroup.not_reductiveCommHopfAlgProperty_coordinateHopfAlgebra K hM.genericFiber

end TauCeti.IntegralModel.SIntegerModel
