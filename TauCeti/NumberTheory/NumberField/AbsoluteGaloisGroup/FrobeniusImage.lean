/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.Algebra.Group.Conj
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Images of Frobenius elements under continuous maps out of `G_F`

Let `F` be a number field, `G_F` its absolute Galois group and `Pl` a set of finite places of `F`
of Dirichlet density one. The arithmetic Frobenius lifts above the places of `Pl` are dense in
`G_F` (`TauCeti.GaloisRep.dense_frobeniusSet`). This file reads that density through a continuous
map `φ` out of `G_F`.

For any continuous `φ : G_F → X`, the images of the Frobenius lifts are dense in the image of
`φ`, which is all of their closure when `X` is Hausdorff (`G_F` is compact); a closed condition
holding at the images of the Frobenius lifts holds on the image of `φ`, and two continuous maps
on `X` to a Hausdorff space agreeing at the images of the Frobenius lifts agree on the image of
`φ`. For `X` discrete every condition is closed, so a property of `φ(Frob_w)` for all `w` above
all places outside a finite set holds on all of `φ(G_F)`.

For a continuous homomorphism `φ : G_F → H` to a discrete group, the kernel is open, so `φ`
factors through `Gal(E/F)` for the finite Galois extension `E` fixed by the kernel, and Chebotarev
for `E/F` gives the quantitative form: for every `g ∈ G_F`, the places `v ∈ Pl` with a maximal
ideal `Q` of `O` above them at which every arithmetic Frobenius lift `σ` has `φ σ = φ g` have
Dirichlet density `#C / #φ(G_F)`, where `C` is the conjugacy class of `φ g` in `φ(G_F)`. In
particular there are infinitely many of them.

## Main results

* `TauCeti.GaloisRep.closure_image_frobeniusSet`: `closure (φ '' frobeniusSet Pl) = range φ` for
  continuous `φ` to a Hausdorff space.
* `TauCeti.GaloisRep.range_subset_of_forall_mem_frobeniusSet`: a closed condition at the images
  of the Frobenius lifts holds on the image of `φ`.
* `TauCeti.GaloisRep.eqOn_range_of_forall_mem_frobeniusSet`: continuous maps agreeing at the
  images of the Frobenius lifts agree on the image of `φ`.
* `TauCeti.GaloisRep.forall_apply_of_forall_mem_frobeniusSet_compl`: for discrete `X`, a property
  of the images of all Frobenius lifts outside a finite set of places holds on `φ(G_F)`.
* `TauCeti.GaloisRep.hasDirichletDensity_setOf_forall_apply_eq`: the Chebotarev density of the
  places whose Frobenius lifts map to `φ g`, for `φ` to a discrete group.
* `TauCeti.GaloisRep.infinite_setOf_forall_apply_eq`: there are infinitely many such places.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974), 6.12.
* J.-P. Serre, *Quelques applications du théorème de densité de Chebotarev*, Publ. Math. IHÉS 54
  (1981), §2.1, Théorème 1.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] {Pl : Set (HeightOneSpectrum (𝓞 F))}

section Topological

variable {X : Type*} [TopologicalSpace X] {φ : Field.absoluteGaloisGroup F → X}

/-- **The images of Frobenius lifts are dense in the image.** For a continuous map `φ` out of
`G_F` and a set `Pl` of places of Dirichlet density one, every point of the image of `φ` is in
the closure of the images of the Frobenius lifts above `Pl`. -/
theorem range_subset_closure_image_frobeniusSet (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    Set.range φ ⊆ closure (φ '' frobeniusSet Pl) := by
  rw [← Set.image_univ, ← (dense_frobeniusSet hPl).closure_eq]
  exact image_closure_subset_closure_image hφ

/-- **The images of Frobenius lifts are dense in the compact image.** For a continuous map `φ` out
of `G_F` to a Hausdorff space and a set `Pl` of places of Dirichlet density one, the closure of
the images of the Frobenius lifts above `Pl` is the image of `φ`. -/
theorem closure_image_frobeniusSet [T2Space X] (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    closure (φ '' frobeniusSet Pl) = Set.range φ :=
  (closure_minimal (Set.image_subset_range _ _) (isCompact_range hφ).isClosed).antisymm
    (range_subset_closure_image_frobeniusSet hφ hPl)

/-- A closed condition holding at the images of the Frobenius lifts above a set of places of
Dirichlet density one holds on the image of `φ`. -/
theorem range_subset_of_forall_mem_frobeniusSet {C : Set X} (hC : IsClosed C)
    (hφ : Continuous φ) (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ frobeniusSet Pl, φ Φ ∈ C) : Set.range φ ⊆ C :=
  (range_subset_closure_image_frobeniusSet hφ hPl).trans
    (closure_minimal (Set.image_subset_iff.2 h) hC)

/-- **Agreement at Frobenius images.** Two continuous maps on `X` to a Hausdorff space that agree
at the images of the Frobenius lifts above a set of places of Dirichlet density one agree on the
image of `φ`. -/
theorem eqOn_range_of_forall_mem_frobeniusSet {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g) (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ frobeniusSet Pl, f (φ Φ) = g (φ Φ)) : Set.EqOn f g (Set.range φ) := by
  rintro _ ⟨σ, rfl⟩
  exact congrFun ((hf.comp hφ).ext_on (dense_frobeniusSet hPl) (hg.comp hφ) h) σ

/-- **Properties of Frobenius images outside a finite set.** For a continuous map `φ` out of
`G_F` to a discrete space, a property of `φ Φ` for all arithmetic Frobenius lifts `Φ` above all
places outside a finite set `S` holds at `φ σ` for every `σ ∈ G_F`. -/
theorem forall_apply_of_forall_mem_frobeniusSet_compl [DiscreteTopology X] (hφ : Continuous φ)
    {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite) {p : X → Prop}
    (h : ∀ Φ ∈ frobeniusSet Sᶜ, p (φ Φ)) (σ : Field.absoluteGaloisGroup F) : p (φ σ) :=
  range_subset_of_forall_mem_frobeniusSet (isClosed_discrete {x | p x}) hφ
    (by simpa using (NumberField.Set.hasDirichletDensity_of_finite hS).compl) h ⟨σ, rfl⟩

end Topological

section Discrete

variable {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H]
  {φ : Field.absoluteGaloisGroup F →* H}

omit [NumberField F] in
/-- The kernel of a continuous homomorphism from `G_F` to a discrete group is open. -/
theorem isOpen_ker (hφ : Continuous φ) : IsOpen (φ.ker : Set (Field.absoluteGaloisGroup F)) := by
  rw [MonoidHom.coe_ker]
  exact (isOpen_discrete _).preimage hφ

/-- The kernel of a continuous homomorphism from `G_F` to a discrete group is the fixing subgroup
of its fixed field. -/
theorem fixingSubgroup_fixedField_ker (hφ : Continuous φ) :
    (IntermediateField.fixedField φ.ker).fixingSubgroup = φ.ker := by
  have : IsGalois F (AlgebraicClosure F) := {}
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨φ.ker, Subgroup.isClosed_of_isOpen _ (isOpen_ker hφ)⟩

/-- The fixed field of the kernel of a continuous homomorphism from `G_F` to a discrete group is
a finite Galois extension of `F`. -/
theorem finiteDimensional_fixedField_ker_and_isGalois (hφ : Continuous φ) :
    FiniteDimensional F (IntermediateField.fixedField φ.ker) ∧
      IsGalois F (IntermediateField.fixedField φ.ker) := by
  have : IsGalois F (AlgebraicClosure F) := {}
  have h := fixingSubgroup_fixedField_ker hφ
  refine (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).1 ⟨?_, ?_⟩
  · rw [h]
    exact isOpen_ker hφ
  · rw [h]
    exact φ.normal_ker

/-- For the fixed field `E` of the kernel of `φ`, an element of `G_F` restricts to the identity
of `E` exactly when it lies in the kernel of `φ`. -/
theorem restrictNormalHom_eq_one_iff (hφ : Continuous φ)
    [Normal F (IntermediateField.fixedField φ.ker)] (σ : Field.absoluteGaloisGroup F) :
    AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker) σ = 1 ↔ φ σ = 1 := by
  have hk := (IntermediateField.restrictNormalHom_ker _).trans (fixingSubgroup_fixedField_ker hφ)
  exact SetLike.ext_iff.1 hk σ

/-- The restriction to the fixed field `E` of the kernel of `φ`, as a homomorphism out of
`G_F`. -/
noncomputable abbrev restrictFixedFieldKer
    [Normal F (IntermediateField.fixedField φ.ker)] :
    Field.absoluteGaloisGroup F →* Gal(IntermediateField.fixedField φ.ker / F) :=
  AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker)

/-- For the fixed field `E` of the kernel of `φ`, two elements of `G_F` have the same image under
`φ` exactly when they have the same restriction to `E`. -/
theorem apply_eq_apply_iff_restrictNormalHom_eq (hφ : Continuous φ)
    [Normal F (IntermediateField.fixedField φ.ker)] (σ g : Field.absoluteGaloisGroup F) :
    φ σ = φ g ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker) σ =
      AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker) g := by
  rw [MonoidHom.eq_iff φ, MonoidHom.mem_ker, ← restrictNormalHom_eq_one_iff hφ]
  exact ⟨fun h ↦ (MonoidHom.eq_iff (restrictFixedFieldKer (φ := φ))).2 h,
    fun h ↦ (MonoidHom.eq_iff (restrictFixedFieldKer (φ := φ))).1 h⟩

/-- For the fixed field `E` of the kernel of `φ`, the Galois group `Gal(E/F)` is the image
`φ(G_F)`, matching `σ|_E` with `φ σ`. -/
noncomputable def restrictNormalHomRangeEquiv (hφ : Continuous φ)
    [Normal F (IntermediateField.fixedField φ.ker)] :
    Gal(IntermediateField.fixedField φ.ker / F) ≃* φ.range :=
  (QuotientGroup.quotientKerEquivOfSurjective (restrictFixedFieldKer (φ := φ))
      (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (Subgroup.ext fun σ ↦
      (restrictNormalHom_eq_one_iff hφ σ).trans (MonoidHom.mem_ker).symm)).trans
        (QuotientGroup.quotientKerEquivRange φ))

/-- `restrictNormalHomRangeEquiv` sends `σ|_E` to `φ σ`. -/
theorem restrictNormalHomRangeEquiv_restrictNormalHom (hφ : Continuous φ)
    [Normal F (IntermediateField.fixedField φ.ker)] (g : Field.absoluteGaloisGroup F) :
    restrictNormalHomRangeEquiv hφ
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker) g) =
      ⟨φ g, g, rfl⟩ := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective (restrictFixedFieldKer (φ := φ))
      (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F))).symm
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField φ.ker) g) =
          (g : _ ⧸ (restrictFixedFieldKer (φ := φ)).ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp only [restrictNormalHomRangeEquiv, MulEquiv.trans_apply]
  rw [h]
  rfl

/-- **Chebotarev density for the images of Frobenius lifts.** Let `φ : G_F → H` be a continuous
homomorphism to a discrete group, `Pl` a set of finite places of Dirichlet density one and
`g ∈ G_F`. The places `v ∈ Pl` with a maximal ideal `Q` of `O` above them at which every
arithmetic Frobenius lift `σ` has `φ σ = φ g` have Dirichlet density `#C / #φ(G_F)`, where `C` is
the conjugacy class of `φ g` in `φ(G_F)`. -/
theorem hasDirichletDensity_setOf_forall_apply_eq (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (g : Field.absoluteGaloisGroup F) :
    NumberField.Set.HasDirichletDensity
      {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
        Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
          IsArithFrobAtIntegralPrime σ Q → φ σ = φ g}
      ((Nat.card (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier : ℝ) /
        (Nat.card φ.range : ℝ)) := by
  set E := IntermediateField.fixedField φ.ker
  obtain ⟨hfin, hgal⟩ := finiteDimensional_fixedField_ker_and_isGalois hφ
  have : NumberField E := NumberField.of_module_finite F E
  have hD := hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime E hPl g
  have hcard : ((Nat.card (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier : ℝ) /
      (Nat.card (E ≃ₐ[F] E) : ℝ)) =
      ((Nat.card (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier : ℝ) /
        (Nat.card φ.range : ℝ)) := by
    rw [← restrictNormalHomRangeEquiv_restrictNormalHom hφ g, MulEquiv.card_carrier_mk_apply,
      Nat.card_congr (restrictNormalHomRangeEquiv hφ).toEquiv]
  rw [hcard] at hD
  refine hD.of_finite_symmDiff ((Chebotarev.ramifiedPrimes F E).finite_toSet.subset ?_)
  simp only [apply_eq_apply_iff_restrictNormalHom_eq hφ]
  rintro v (⟨⟨hv, hQ⟩, hn⟩ | ⟨⟨hv, -, hQ⟩, hn⟩)
  · by_contra hr
    exact hn ⟨hv, hr, hQ⟩
  · exact (hn ⟨hv, hQ⟩).elim

/-- **Every element of the image is a Frobenius image infinitely often.** For a continuous
homomorphism `φ : G_F → H` to a discrete group, a set `Pl` of finite places of Dirichlet density
one and `g ∈ G_F`, infinitely many places `v ∈ Pl` have a maximal ideal `Q` of `O` above them at
which every arithmetic Frobenius lift `σ` has `φ σ = φ g`. -/
theorem infinite_setOf_forall_apply_eq (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) (g : Field.absoluteGaloisGroup F) :
    {v | v ∈ Pl ∧ ∃ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsMaximal ∧
      Q.under (𝓞 F) = v.asIdeal ∧ ∀ σ : Field.absoluteGaloisGroup F,
        IsArithFrobAtIntegralPrime σ Q → φ σ = φ g}.Infinite := by
  have : Finite φ.range := by
    have := ((isCompact_range hφ).finite_of_discrete).to_subtype
    rwa [← MonoidHom.coe_range] at this
  have : Nonempty (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier :=
    ⟨⟨_, ConjClasses.mem_carrier_mk⟩⟩
  exact (hasDirichletDensity_setOf_forall_apply_eq hφ hPl g).infinite
    (div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

end Discrete

end TauCeti.GaloisRep
