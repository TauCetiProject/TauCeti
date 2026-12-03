/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.FieldTheory.Galois.FixedField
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

/-- **The images of Frobenius lifts are dense in the compact image.** For a continuous map `φ` out
of `G_F` to a Hausdorff space and a set `Pl` of places of Dirichlet density one, the closure of
the images of the Frobenius lifts above `Pl` is the image of `φ`. -/
theorem closure_image_frobeniusSet [T2Space X] (hφ : Continuous φ)
    (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    closure (φ '' frobeniusSet Pl) = Set.range φ :=
  (closure_minimal (Set.image_subset_range _ _) (isCompact_range hφ).isClosed).antisymm
    (hφ.range_subset_closure_image_dense (dense_frobeniusSet hPl))

/-- A closed condition holding at the images of the Frobenius lifts above a set of places of
Dirichlet density one holds on the image of `φ`. -/
theorem range_subset_of_forall_mem_frobeniusSet {C : Set X} (hC : IsClosed C)
    (hφ : Continuous φ) (hPl : NumberField.Set.HasDirichletDensity Pl 1)
    (h : ∀ Φ ∈ frobeniusSet Pl, φ Φ ∈ C) : Set.range φ ⊆ C :=
  (hφ.range_subset_closure_image_dense (dense_frobeniusSet hPl)).trans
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
  -- `φ` factors through `Gal(E/F)`, for `E` the finite Galois extension fixed by its open kernel
  set E := IntermediateField.fixedField φ.ker
  have : IsGalois F (AlgebraicClosure F) := {}
  have hopen : IsOpen (φ.ker : Set (Field.absoluteGaloisGroup F)) :=
    (isOpen_discrete {1}).preimage hφ
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_fixedField_of_isOpen hopen
  have : Normal F E := IntermediateField.normal_fixedField (hH := φ.normal_ker) _
  have : IsGalois F E := IsGalois.mk
  have : NumberField E := NumberField.of_module_finite F E
  have hker : (AlgEquiv.restrictNormalHom E).ker = φ.ker :=
    (IntermediateField.restrictNormalHom_ker E).trans
      (IntermediateField.fixingSubgroup_fixedField_of_isOpen hopen)
  have hφE (σ : Field.absoluteGaloisGroup F) :
      φ σ = φ g ↔ AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E g := by
    rw [φ.eq_iff, ← hker]
    exact (MonoidHom.eq_iff _).symm
  -- `Gal(E/F) ≃* φ(G_F)`, sending `σ|_E` to `φ σ`. The restriction is typed with domain `G_F`,
  -- the domain of `φ`, so that the lemmas about `MonoidHom.rangeEquivRange` rewrite inside `e`.
  let r : Field.absoluteGaloisGroup F →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  let e : Gal(E/F) ≃* φ.range := (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr
    (MonoidHom.range_eq_top (f := r) |>.2 (AlgEquiv.restrictNormalHom_surjective _)).symm)).trans
      (MonoidHom.rangeEquivRange r φ hker)
  have he : e (AlgEquiv.restrictNormalHom E g) = ⟨φ g, g, rfl⟩ := by
    ext
    simp only [e, MulEquiv.trans_apply]
    rw [← φ.coe_rangeRestrict g, ← MonoidHom.rangeEquivRange_rangeRestrict (f := r) hker g]
    refine congrArg (fun x ↦ (MonoidHom.rangeEquivRange r φ hker x : H)) (Subtype.ext ?_)
    rw [MulEquiv.subgroupCongr_apply, Subgroup.topEquiv_symm_apply_coe,
      MonoidHom.coe_rangeRestrict]
    -- `r` is `restrictNormalHom E`, retyped with domain `G_F`
    rfl
  have hD := hasDirichletDensity_setOf_forall_isArithFrobAtIntegralPrime E hPl g
  have hcard : ((Nat.card (ConjClasses.mk (AlgEquiv.restrictNormalHom E g)).carrier : ℝ) /
      (Nat.card (E ≃ₐ[F] E) : ℝ)) =
      ((Nat.card (ConjClasses.mk (⟨φ g, g, rfl⟩ : φ.range)).carrier : ℝ) /
        (Nat.card φ.range : ℝ)) := by
    rw [← he, MulEquiv.card_carrier_mk_apply, Nat.card_congr e.toEquiv]
  rw [hcard] at hD
  refine hD.of_finite_symmDiff ((Chebotarev.ramifiedPrimes F E).finite_toSet.subset ?_)
  intro v hv
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Finset.mem_coe, hφE] at hv ⊢
  grind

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
