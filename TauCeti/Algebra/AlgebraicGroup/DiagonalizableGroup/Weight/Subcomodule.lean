/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Weight spaces of stable submodules

Let `π : C → R[X]` present a homomorphism `D(X) → G` from a diagonalizable group, and let `V` be a
representation of `G`. A submodule `N` of `V` is stable under `D(X)` exactly when it is the sum of
its intersections with the weight spaces of `V`. The submodules stable under `G`, or under a closed
subgroup of `G` through which `D(X) → G` factors, have this property. For such an `N` the sum is
direct, and over a field a finite-dimensional `N` has a basis of weight vectors.

## Main declarations

* `TauCeti.DiagonalizableGroup.weightSpace_corestrict`: restriction to a subgroup containing the
  image of `D(X)` keeps the weight spaces.
* `TauCeti.Subcomodule.toSubmodule_eq_iSup_inf_weightSpace` and
  `BialgHom.toSubmodule_eq_iSup_inf_weightSpace_of_le_ker`: a submodule stable under `G`, or under a
  closed subgroup containing the image of `D(X)`, is the sum of its intersections with the weight
  spaces.
* `TauCeti.Subcomodule.iSup_toSubmodule_inf_weightSpace`: the weight space of a sum of
  subrepresentations is the sum of their weight spaces.
* `TauCeti.DiagonalizableGroup.span_eq_iSup_inf_weightSpace`: so is the span of a set of weight
  vectors.
* `TauCeti.DiagonalizableGroup.isInternal_comap_weightSpace_of_eq_iSup`: this sum is direct.
* `TauCeti.DiagonalizableGroup.exists_basis_mem_weightSpace_of_eq_iSup`: a finite-dimensional
  stable subspace has a basis of weight vectors.
* `TauCeti.DiagonalizableGroup.finrank_inf_weightSpace_eq_card`: such a basis has as many vectors of
  weight `y` as the dimension of the `y`-weight space of the subspace.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §2.11.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.DiagonalizableGroup

section Subcomodule

variable {R C D V X : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid V] [Module R V] [Comodule R C V]

variable (V) in
/-- The weight spaces of a representation of `G` restricted to a subgroup `B`, for a homomorphism
`D(X) → B`, are the weight spaces of the representation of `G` for the composite `D(X) → G`. -/
theorem weightSpace_corestrict (f : C →ₗc[R] D) (π : D →ₗc[R] MonoidAlgebra R X) (x : X) :
    letI : Comodule R D V := Comodule.Corestrict f
    weightSpace V π x = weightSpace V (π.comp f) x := by
  let : Comodule R D V := Comodule.Corestrict f
  ext v
  simp only [mem_weightSpace, Comodule.corestrict_coact_apply, TensorProduct.map_map,
    LinearMap.id_comp, CoalgHom.toLinearMap_eq_ofClass, CoalgHom.comp_toLinearMap]

/-- **A subrepresentation is the sum of its intersections with the weight spaces.** -/
theorem _root_.TauCeti.Subcomodule.toSubmodule_eq_iSup_inf_weightSpace (N : Subcomodule R C V)
    (π : C →ₗc[R] MonoidAlgebra R X) :
    N.toSubmodule = ⨆ x, N.toSubmodule ⊓ weightSpace V π x := by
  let : Comodule R (MonoidAlgebra R X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace]
  rw [← N.corestrict_toSubmodule π]
  exact (Submodule.coact_mem_range_iff_eq_iSup_inf_weightSpace _).mp
    fun _ hv ↦ (N.corestrict π).coact_mem hv

/-- **Taking a weight space commutes with sums of subrepresentations.** -/
theorem _root_.TauCeti.Subcomodule.iSup_toSubmodule_inf_weightSpace {κ : Sort*}
    (N : κ → Subcomodule R C V) (π : C →ₗc[R] MonoidAlgebra R X) (x : X) :
    (⨆ i, (N i).toSubmodule) ⊓ weightSpace V π x =
      ⨆ i, (N i).toSubmodule ⊓ weightSpace V π x := by
  refine le_antisymm ?_ (iSup_le fun i ↦ inf_le_inf_right _ (le_iSup (fun i ↦ (N i).toSubmodule) i))
  rintro v ⟨hv, hvx⟩
  -- The projection onto the weight space fixes `v` and maps every `N i` into itself.
  let p := Comodule.convolutionAction (M := V)
    (π.convPrecomp (WithConv.toConv (Comodule.monoidCoeff R X x)))
  have hp (i : κ) {w : V} (hw : w ∈ N i) : p w ∈ N i := by
    rw [Comodule.convolutionAction_apply, LinearMap.tensorComponent_def]
    exact (N i).rid_lTensor_coact_mem _ hw
  have hle : ⨆ i, (N i).toSubmodule ≤ (⨆ i, (N i).toSubmodule ⊓ weightSpace V π x).comap p :=
    iSup_le fun i w hw ↦ Submodule.mem_iSup_of_mem i
      ⟨hp i hw, convolutionAction_convPrecomp_monoidCoeff_mem_weightSpace π x w⟩
  have h : p v ∈ ⨆ i, (N i).toSubmodule ⊓ weightSpace V π x := hle hv
  rwa [show p v = v from convolutionAction_convPrecomp_monoidCoeff_of_mem hvx] at h

/-- The span of a set of weight vectors is the sum of its intersections with the weight spaces. -/
theorem span_eq_iSup_inf_weightSpace {π : C →ₗc[R] MonoidAlgebra R X} {s : Set V}
    (hs : ∀ v ∈ s, ∃ x, v ∈ weightSpace V π x) :
    Submodule.span R s = ⨆ x, Submodule.span R s ⊓ weightSpace V π x := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
  obtain ⟨x, hx⟩ := hs v hv
  exact Submodule.mem_iSup_of_mem x ⟨Submodule.subset_span hv, hx⟩

end Subcomodule

open scoped Classical in
/-- **A stable submodule is the internal direct sum of its weight spaces.** Here `N` is stable
under `D(X)` in the sense that it is the sum of its intersections with the weight spaces. -/
theorem isInternal_comap_weightSpace_of_eq_iSup {R C V X : Type*} [CommRing R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] [AddCommGroup V] [Module R V] [Comodule R C V]
    {π : C →ₗc[R] MonoidAlgebra R X} {N : Submodule R V} (hN : N = ⨆ x, N ⊓ weightSpace V π x) :
    DirectSum.IsInternal fun x ↦ (weightSpace V π x).comap N.subtype := by
  simpa using DirectSum.isInternal_submodule_comap_subtype
    ((isInternal_weightSpace V π).submodule_iSupIndep.mono fun _ ↦ inf_le_right) hN.symm

section StableSubspace

variable {k C V X : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommGroup V] [Module k V] [Comodule k C V] {π : C →ₗc[k] MonoidAlgebra k X}
  {N : Submodule k V}

/-- **A finite-dimensional stable subspace has a basis of weight vectors.** Here `N` is stable
under `D(X)` in the sense that it is the sum of its intersections with the weight spaces. -/
theorem exists_basis_mem_weightSpace_of_eq_iSup [FiniteDimensional k N]
    (hN : N = ⨆ x, N ⊓ weightSpace V π x) :
    ∃ (x : Fin (finrank k N) → X) (b : Basis (Fin (finrank k N)) k N),
      ∀ i, (b i : V) ∈ weightSpace V π (x i) := by
  let : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace] at hN ⊢
  let N' : Subcomodule k (MonoidAlgebra k X) V := Subcomodule.ofSubmodule N
    (N.coact_mem_range_iff_eq_iSup_inf_weightSpace.mpr hN)
  have hN' : N'.toSubmodule = N :=
    N'.toSubmodule_carrier.trans (Subcomodule.ofSubmodule_carrier _ _)
  let e' : N' ≃ₗ[k] N := N'.toSubmoduleEquiv ≪≫ₗ LinearEquiv.ofEq _ _ hN'
  have : FiniteDimensional k N' := Module.Finite.equiv e'.symm
  obtain ⟨ι, _, b, x, hb⟩ := Comodule.exists_basis_mem_weightSpace k X N'
  simp only [Comodule.weightSpace_subcomodule, Submodule.mem_comap] at hb
  let e : ι ≃ Fin (finrank k N) := Fintype.equivFinOfCardEq (finrank_eq_card_basis (b.map e')).symm
  exact ⟨x ∘ e.symm, (b.map e').reindex e, fun i ↦ by simpa [e'] using hb (e.symm i)⟩

/-- In a basis of `N` of weight vectors, the dimension of the `y`-weight space of `N` is the number
of basis vectors of weight `y`. -/
theorem finrank_inf_weightSpace_eq_card {ι : Type*} (b : Basis ι k N) {x : ι → X}
    (hb : ∀ i, (b i : V) ∈ weightSpace V π (x i)) (y : X) :
    finrank k (N ⊓ weightSpace V π y : Submodule k V) = Nat.card {i // x i = y} := by
  have hN : N = ⨆ x, N ⊓ weightSpace V π x := by
    have h := span_eq_iSup_inf_weightSpace (Set.forall_mem_range.mpr fun i ↦ ⟨x i, hb i⟩)
    rwa [b.span_range_coe] at h
  let : Comodule k (MonoidAlgebra k X) V := Comodule.Corestrict π
  simp only [weightSpace_eq_comoduleWeightSpace] at hb hN
  rw [weightSpace_eq_comoduleWeightSpace]
  let N' : Subcomodule k (MonoidAlgebra k X) V := Subcomodule.ofSubmodule N
    (N.coact_mem_range_iff_eq_iSup_inf_weightSpace.mpr hN)
  have hN' : N'.toSubmodule = N :=
    N'.toSubmodule_carrier.trans (Subcomodule.ofSubmodule_carrier _ _)
  let b' : Basis ι k N' := b.map (N'.toSubmoduleEquiv ≪≫ₗ LinearEquiv.ofEq _ _ hN').symm
  rw [← b'.finrank_comoduleWeightSpace_eq_card x
      (fun i ↦ by simpa [b', Comodule.weightSpace_subcomodule] using hb i) y,
    Comodule.weightSpace_subcomodule, ← Submodule.map_comap_subtype]
  exact Submodule.finrank_map_subtype_eq N _

end StableSubspace

end TauCeti.DiagonalizableGroup

namespace BialgHom

open TauCeti TauCeti.DiagonalizableGroup

variable {R H M X : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [AddCommMonoid M]
  [Module R M] [Comodule R H M] [Monoid X] {π : H →ₐc[R] MonoidAlgebra R X} {I : HopfIdeal R H}

/-- **A stable submodule is the sum of its weight spaces.** Let `π` present a homomorphism
`D(X) → G = Spec H` that factors through the closed subgroup `B = Spec (H ⧸ I)`. A submodule `N` of
a representation of `G` that `B` stabilizes is the sum of its intersections with the weight spaces
of `D(X)`. The sum is direct
(`TauCeti.DiagonalizableGroup.isInternal_comap_weightSpace_of_eq_iSup`). For the dynamic parabolic
subgroup `B` of a cocharacter of `D(X)` the hypothesis `hT` is
`BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_ker`. -/
theorem toSubmodule_eq_iSup_inf_weightSpace_of_le_ker
    (hT : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom) :
    letI := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
    ∀ N : Subcomodule R (CommHopfAlgCat.quotient (.of R H) I) M,
      N.toSubmodule = ⨆ x, N.toSubmodule ⊓ weightSpace M π.toCoalgHom x := by
  let := Comodule.Corestrict (M := M) (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
  intro N
  let πI : CommHopfAlgCat.quotient (.of R H) I →ₐc[R] MonoidAlgebra R X :=
    Bialgebra.Quotient.liftBialgHom I.toIdeal π hT
  have hc : πI.comp (CommHopfAlgCat.mkQuotient (.of R H) I).hom = π :=
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom I.toIdeal π hT
  have h (x : X) : weightSpace M πI.toCoalgHom x = weightSpace M π.toCoalgHom x :=
    (weightSpace_corestrict M (CommHopfAlgCat.mkQuotient (.of R H) I).hom.toCoalgHom
      πI.toCoalgHom x).trans (congrArg (fun φ : H →ₐc[R] _ ↦ weightSpace M φ.toCoalgHom x) hc)
  simpa only [h] using N.toSubmodule_eq_iSup_inf_weightSpace πI.toCoalgHom

end BialgHom
